import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.Discrete.Lesson85

/-!
Урок 85. Деревья и формулы: структура управляет доказательством

Цель: перенести структурную индукцию на ветвящиеся данные и семантику.
Предпосылки: №84; max, Finset.union, Bool, функция оценки ℕ→Bool.
BinTree содержит empty и node l r. Для node доступны две гипотезы индукции.
PropForm — синтаксическое дерево, eval — булева семантика, vars — поддержка.
Подготовлены верхняя оценка размера и независимость eval от отсутствующих
переменных. subst заменяет переменную формулой без связывающих операторов.
Блок size_le — чтение оценки; две последние задачи — самостоятельный синтез.

Источник: Mathematics in Lean, разделы 6.3.
Разбор и рисунки: README.md; точные леммы: Cheatsheet.md.
Прочитай примеры, затем сам напиши сигнатуры theorem и доказательства.
-/

#check Nat.le_max_left
#check Nat.le_max_right
#check Finset.mem_union
#check Bool.and_eq_true

inductive BinTree where
  | empty : BinTree
  | node  : BinTree → BinTree → BinTree

namespace BinTree

def size : BinTree → ℕ
  | empty    => 0
  | node l r => size l + size r + 1

def depth : BinTree → ℕ
  | empty    => 0
  | node l r => max (depth l) (depth r) + 1

theorem size_le : ∀ t : BinTree, size t ≤ 2^depth t - 1
  | empty    => Nat.zero_le _
  | node l r => by
    simp only [depth, size]
    calc l.size + r.size + 1
      ≤ (2^l.depth - 1) + (2^r.depth - 1) + 1 := by
          gcongr <;> apply size_le
    _ ≤ (2 ^ max l.depth r.depth - 1) + (2 ^ max l.depth r.depth - 1) + 1 := by
          gcongr <;> simp
    _ ≤ 2 ^ (max l.depth r.depth + 1) - 1 := by
          have : 0 < 2 ^ max l.depth r.depth := by simp
          omega

def flip : BinTree→BinTree
  | empty => empty
  | node l r => node (flip r) (flip l)
end BinTree
inductive PropForm : Type where
  | var (n : ℕ)           : PropForm
  | fls                   : PropForm
  | conj (A B : PropForm) : PropForm
  | disj (A B : PropForm) : PropForm
  | impl (A B : PropForm) : PropForm
namespace PropForm

def eval : PropForm → (ℕ → Bool) → Bool
  | var n,    v => v n
  | fls,      _ => false
  | conj A B, v => A.eval v && B.eval v
  | disj A B, v => A.eval v || B.eval v
  | impl A B, v => ! A.eval v || B.eval v

def vars : PropForm → Finset ℕ
  | var n    => {n}
  | fls      => ∅
  | conj A B => A.vars ∪ B.vars
  | disj A B => A.vars ∪ B.vars
  | impl A B => A.vars ∪ B.vars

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

theorem eval_eq_eval' (A : PropForm) (v1 v2 : ℕ → Bool) (h : ∀ n ∈ A.vars, v1 n = v2 n) :
    A.eval v1 = A.eval v2 := by
  cases A <;> simp_all [eval, vars, fun A => eval_eq_eval' A v1 v2]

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

/- Проверка по памяти: Почему число гипотез зависит от конструктора? Чем Bool отличается от Prop? Воспроизведи №83 coprime_pair. -/

end DrillLean.Discrete.Lesson85
