import Mathlib

set_option autoImplicit false

namespace DrillLean.C08_Hierarchies.Lesson095

/-!
Урок 95. Наследование классов и общий предок

Цель: понять, какие данные и законы получает класс при наследовании
и почему два пути к одному родителю должны использовать согласованные операции.
Предпосылки: C07_Structures №91, class, instance и параметры в квадратных скобках.

Operation α хранит одну бинарную операцию op. Класс Associative α
наследует её и добавляет доказательство ассоциативности; Unital α наследует
операцию и добавляет элемент unit с двумя законами нейтральности.
Запись extends включает данные родителя и делает родительскую структуру
доступной поиску экземпляров. Поэтому из [ToyMonoid α] Lean получает
нужные операции и законы родителей без отдельных явных аргументов.

У ToyMonoid два пути к Operation, но общий предок согласован:
оба пути используют одну и ту же op. В обычной записи BadBundle поля
assocPart и unitPart являются двумя независимыми объектами.
Их наличие само по себе не доказывает совпадение содержащихся в них операций.

Локальная нотация a ⋄ b обозначает Operation.op a b.
Команда export даёт короткое имя assoc для унаследованного закона;
она не создаёт новое доказательство. Команда #synth запрашивает у поиска
экземпляров объект требуемого класса и показывает найденный результат.

В комментариях знак ⊢ обозначает текущую цель; имена с типами показывают,
какие объекты и доказательства уже доступны.
Источник: Mathematics in Lean. Разбор и рисунки: README.md; опорные леммы: Cheatsheet.md.
В заданиях самостоятельно запиши сигнатуры theorem и доказательства.
-/

-- Поле op : α → α → α задаёт данные операции. Закон пока не требуется.
class Operation (α : Type*) where
  op : α → α → α
-- Нотация связывает знак ⋄ с Operation.op; приоритет и ассоциация
-- определяют чтение выражений, а конкретная операция берётся из экземпляра.
local infixl:70 " ⋄ " => Operation.op
-- Наследуется Operation α. Поле assoc относится именно к наследованной
-- операции и утверждает независимость результата от расстановки скобок.
class Associative (α : Type*) extends Operation α where
  assoc : ∀ a b c : α, (a ⋄ b) ⋄ c = a ⋄ (b ⋄ c)
-- Наследуется операция; unit : α — данные, left_unit и right_unit —
-- доказательства того, что этот элемент нейтрален с соответствующей стороны.
class Unital (α : Type*) extends Operation α where
  unit : α
  left_unit : ∀ a, op unit a = a
  right_unit : ∀ a, op a unit = a
-- Два родителя объединяются в один класс с общей операцией.
class ToyMonoid (α : Type*) extends Associative α, Unital α
-- Здесь хранятся две полные записи родителей независимо друг от друга;
-- это не та же конструкция, что совместное наследование ToyMonoid.
structure BadBundle (α : Type*) where
  assocPart : Associative α
  unitPart : Unital α
export Associative (assoc)

-- Конструктор создаёт ToyMonoid из требуемых родительских данных и законов.
-- Его тип показывает, какие части структуры передаются при построении.
#check ToyMonoid.mk
-- Проекция извлекает родителя Associative из ToyMonoid.
-- Она также позволяет найти этот экземпляр автоматически.
#check ToyMonoid.toAssociative
-- Проекция извлекает родителя Unital из той же записи ToyMonoid.
#check ToyMonoid.toUnital

-- Цель сравнивает функции α → α → α, полученные двумя путями к Operation.
-- Обе проекции вычисляются к одному полю общей структуры, поэтому rfl
-- подтверждает равенство без доказательства по отдельным аргументам.
example {α : Type*} [ToyMonoid α] :
    (ToyMonoid.toAssociative.toOperation.op : α → α → α) =
      ToyMonoid.toUnital.toOperation.op := rfl

-- Цель содержит подвыражение a ⋄ Unital.unit. Унаследованный закон
-- Unital.right_unit a утверждает, что оно равно a. rw заменяет только
-- этот фрагмент; обе стороны после замены становятся a ⋄ b.
example {α : Type*} [ToyMonoid α] (a b : α) :
    (a ⋄ Unital.unit) ⋄ b = a ⋄ b := by
  rw [Unital.right_unit]

-- Экземпляр намеренно именованный; сложение и 0 здесь играют роли op и unit.
-- Создаём конкретный ToyMonoid ℕ: op — сложение, unit — нуль.
-- Поля законов заполняются готовыми теоремами об этих же операциях на ℕ.
-- Имя natToy позволяет сослаться на запись, а instance регистрирует её для поиска.
instance natToy : ToyMonoid ℕ where
  op := (· + ·)
  assoc := Nat.add_assoc
  unit := 0
  left_unit := Nat.zero_add
  right_unit := Nat.add_zero
-- Проверяется, что Lean находит зарегистрированную структуру для ℕ;
-- эта команда не доказывает новое равенство натуральных чисел.
#synth ToyMonoid ℕ

/- 1. four_association
Дано: {α : Type*} [ToyMonoid α] (a b c d : α)
Докажи: ((a ⋄ b) ⋄ c) ⋄ d = a ⋄ (b ⋄ (c ⋄ d))

-/
-- Моё прочтение:
-- Здесь напиши theorem four_association с собственной сигнатурой.

/- 2. left_right_inverse_unique
Дано: {α : Type*} [ToyMonoid α] (a b c : α) (hba : b ⋄ a = Unital.unit) (hac : a ⋄ c = Unital.unit)
Докажи: b = c

-/
-- Моё прочтение:
-- Здесь напиши theorem left_right_inverse_unique с собственной сигнатурой.

/- 3. unit_unique
Дано: {α : Type*} [ToyMonoid α] (e : α) (he : ∀ x : α, e ⋄ x = x)
Докажи: e = Unital.unit

-/
-- Моё прочтение:
-- Здесь напиши theorem unit_unique с собственной сигнатурой.

/- 4. natural_operation
Дано: (n : ℕ)
Докажи: n ⋄ n = 2*n

-/
-- Моё прочтение:
-- Здесь напиши theorem natural_operation с собственной сигнатурой.

/- Проверка по памяти. Воспроизведи рисунок наследования из README. Объясни, почему rfl сравнивает два пути ToyMonoid, но не поля произвольного BadBundle. -/

end DrillLean.C08_Hierarchies.Lesson095
