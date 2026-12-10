import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.C06_Discrete.Lesson088

/-!
Урок 88. Деревья и формулы: структура управляет доказательством

Цель: читать рекурсивные определения и доказательства на ветвящихся данных.
Предпосылки: №87, максимум чисел, объединение Finset, булевы значения.

BinTree — тип двоичных деревьев. empty представляет пустое дерево,
node l r строит узел с левым и правым поддеревом. Для доказательства
свойства node l r можно использовать уже доказанные свойства обоих
меньших поддеревьев; поэтому появляются два рекурсивных обращения.
size считает узлы, depth измеряет длину самого длинного пути от корня.

PropForm — другой индуктивный тип: дерево записи логической формулы.
Его объект пока является синтаксисом, а не доказательством истинности.
Функция eval получает формулу и оценку v : ℕ → Bool, сопоставляющую каждой
переменной булево значение. Результат eval тоже Bool; его нужно отличать
от утверждений типа Prop, в которых формулируются теоремы об eval.

vars возвращает конечный набор номеров использованных переменных.
Подготовленная теорема eval_eq_eval показывает, почему значения остальных
переменных не влияют на результат. subst заменяет выбранную переменную
формулой; в этом синтаксисе нет кванторов или других связывающих операторов.

В комментариях знак ⊢ обозначает текущую цель; имена с типами показывают,
какие объекты и доказательства уже доступны.
Источник: Mathematics in Lean. Разбор и рисунки: README.md; опорные леммы: Cheatsheet.md.
В заданиях самостоятельно запиши сигнатуры theorem и доказательства.
-/

-- Для a,b : ℕ доказывает a ≤ max a b.
-- Это способ сравнить глубину левого поддерева с максимумом двух глубин.
#check Nat.le_max_left
-- Аналогично доказывает b ≤ max a b для правого аргумента максимума.
#check Nat.le_max_right
-- n ∈ s ∪ t ↔ n ∈ s ∨ n ∈ t.
-- Помогает читать принадлежность переменной набору vars составной формулы.
#check Finset.mem_union
-- Связывает утверждение (a && b) = true с утверждением
-- a = true ∧ b = true; в сигнатуре они соединены равенством утверждений.
-- Булева операция && и логическое «и» ∧ находятся на разных уровнях.
#check Bool.and_eq_true

-- empty — значение типа BinTree. node — конструктор с двумя
-- аргументами BinTree; результат тоже BinTree.
inductive BinTree where
  | empty : BinTree
  | node  : BinTree → BinTree → BinTree

namespace BinTree

-- Пустое дерево имеет размер 0. Узел считает размеры обоих поддеревьев
-- и добавляет единицу за собственный корень.
def size : BinTree → ℕ
  | empty    => 0
  | node l r => size l + size r + 1

-- Глубина пустого дерева равна 0. У узла выбирается большая из глубин
-- двух поддеревьев и добавляется один уровень за корень.
def depth : BinTree → ℕ
  | empty    => 0
  | node l r => max (depth l) (depth r) + 1

-- Теорема задана по формам дерева. Для empty цель имеет нулевую левую
-- часть, поэтому подходит Nat.zero_le. Для node l r рекурсивные вызовы
-- size_le l и size_le r дают оценки размеров двух поддеревьев.
theorem size_le : ∀ t : BinTree, size t ≤ 2^depth t - 1
  | empty    => Nat.zero_le _
  | node l r => by
    -- Раскрываются size и depth только внешнего узла. Цель теперь сравнивает
    -- l.size + r.size + 1 с выражением через max l.depth r.depth.
    simp only [depth, size]
    calc l.size + r.size + 1
      -- Первый переход заменяет каждый размер его рекурсивной верхней оценкой.
      -- gcongr сводит неравенство суммы к неравенствам для её слагаемых,
      -- а apply size_le использует подготовленную оценку меньшего дерева.
      ≤ (2^l.depth - 1) + (2^r.depth - 1) + 1 := by
          gcongr <;> apply size_le
    -- Второй переход увеличивает обе глубины до их максимума.
    -- gcongr переносит сравнение к показателям степени; simp подтверждает,
    -- что каждый аргумент не больше max.
    _ ≤ (2 ^ max l.depth r.depth - 1) + (2 ^ max l.depth r.depth - 1) + 1 := by
          gcongr <;> simp
    -- Последний переход объединяет два одинаковых слагаемых в оценку для
    -- следующего уровня. Положительность степени двойки контролирует
    -- натуральное вычитание единицы; оставшуюся арифметику проверяет omega.
    _ ≤ 2 ^ (max l.depth r.depth + 1) - 1 := by
          have : 0 < 2 ^ max l.depth r.depth := by simp
          omega

-- Отражение оставляет empty и меняет поддеревья местами у node,
-- рекурсивно отражая каждое из них.
def flip : BinTree→BinTree
  | empty => empty
  | node l r => node (flip r) (flip l)
end BinTree
-- var n хранит номер переменной; fls — символ ложности.
-- conj, disj и impl соединяют две меньшие формулы в новую синтаксическую запись.
inductive PropForm : Type where
  | var (n : ℕ)           : PropForm
  | fls                   : PropForm
  | conj (A B : PropForm) : PropForm
  | disj (A B : PropForm) : PropForm
  | impl (A B : PropForm) : PropForm
namespace PropForm

-- Для var n значение берётся из v n; fls оценивается как false.
-- Составная формула сначала оценивает две части при том же v,
-- затем применяет &&, || или булеву формулу импликации !A || B.
def eval : PropForm → (ℕ → Bool) → Bool
  | var n,    v => v n
  | fls,      _ => false
  | conj A B, v => A.eval v && B.eval v
  | disj A B, v => A.eval v || B.eval v
  | impl A B, v => ! A.eval v || B.eval v

-- У переменной используется единственный номер n, у fls — ни одного.
-- Каждый бинарный конструктор объединяет наборы номеров обеих частей;
-- повторные появления переменной не создают повторов в Finset.
def vars : PropForm → Finset ℕ
  | var n    => {n}
  | fls      => ∅
  | conj A B => A.vars ∪ B.vars
  | disj A B => A.vars ∪ B.vars
  | impl A B => A.vars ∪ B.vars

-- Даны оценки v1 и v2 и h об их совпадении на A.vars.
-- Для var n из h берётся равенство в точке n; у fls обе оценки дают false.
-- В составной формуле vars раскрывается в объединение, поэтому h даёт
-- совпадение на переменных каждой части. Рекурсивные вызовы доказывают
-- равенство оценок частей, а simp_all переносит их через соответствующую булеву операцию.
theorem eval_eq_eval : ∀ (A : PropForm) (v1 v2 : ℕ → Bool),
    (∀ n ∈ A.vars, v1 n = v2 n) → A.eval v1 = A.eval v2
  | var n, v1, v2, h    => by simp_all [vars, eval]
  | fls, v1, v2, h      => by simp_all [eval]
  | conj A B, v1, v2, h => by
      simp_all [vars, eval, eval_eq_eval A v1 v2, eval_eq_eval B v1 v2]
  | disj A B, v1, v2, h => by
      simp_all [vars, eval, eval_eq_eval A v1 v2, eval_eq_eval B v1 v2]
  | impl A B, v1, v2, h => by
      simp_all [vars, eval, eval_eq_eval A v1 v2, eval_eq_eval B v1 v2]

-- Та же зависимость доказывается в тактической форме. cases A разбирает
-- конструкторы формулы; <;> запускает последующее упрощение во всех ветвях.
-- Рекурсивные обращения eval_eq_eval' применяются к меньшим подформулам;
-- simp_all использует ограничения h и их раскрытые наборы переменных.
theorem eval_eq_eval' (A : PropForm) (v1 v2 : ℕ → Bool) (h : ∀ n ∈ A.vars, v1 n = v2 n) :
    A.eval v1 = A.eval v2 := by
  cases A <;> simp_all [eval, vars, fun A => eval_eq_eval' A v1 v2]

-- Аргументы: исходная формула, номер m и формула C для замены.
-- В var n проверяется n = m; при совпадении возвращается C.
-- В составных формулах тот же номер и та же замена передаются обеим частям.
def subst : PropForm → ℕ → PropForm → PropForm
  | var n,    m, C => if n = m then C else var n
  | fls,      _, _ => fls
  | conj A B, m, C => conj (A.subst m C) (B.subst m C)
  | disj A B, m, C => disj (A.subst m C) (B.subst m C)
  | impl A B, m, C => impl (A.subst m C) (B.subst m C)

end PropForm


/- 1. tree_depth_bound
Дано:
  (t : BinTree)
Докажи:
  t.depth ≤ t.size

-/
-- Моё прочтение:
-- Здесь напиши theorem tree_depth_bound с собственными параметрами и доказательством.

/- 2. tree_flip_size
Дано:
  (t : BinTree)
Докажи:
  (BinTree.flip t).size=t.size

-/
-- Моё прочтение:
-- Здесь напиши theorem tree_flip_size с собственными параметрами и доказательством.

/- 3. substitution_absent
Дано:
  (A : PropForm) (n : ℕ) (C : PropForm) (h : n∉A.vars)
Докажи:
  A.subst n C = A

-/
-- Моё прочтение:
-- Здесь напиши theorem substitution_absent с собственными параметрами и доказательством.

/- 4. substitution_semantics
Дано:
  (A : PropForm) (n : ℕ) (C : PropForm) (v : ℕ→Bool)
Докажи:
  (A.subst n C).eval v = A.eval (fun m => if m=n then C.eval v else v m)
Итог: связываем операцию над синтаксисом с изменением оценки.
-/
-- Моё прочтение:
-- Здесь напиши theorem substitution_semantics с собственными параметрами и доказательством.

/- Проверка по памяти: Почему число гипотез зависит от конструктора? Чем Bool отличается от Prop? Воспроизведи №86 coprime_pair. -/

end DrillLean.C06_Discrete.Lesson088
