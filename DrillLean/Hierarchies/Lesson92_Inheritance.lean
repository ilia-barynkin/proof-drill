import Mathlib

set_option autoImplicit false

namespace DrillLean.Hierarchies.Lesson92

/-!
Урок 92. Наследование классов и общий предок
Источник: Mathematics in Lean, §8.1.
https://leanprover-community.github.io/mathematics_in_lean/C08_Hierarchies.html

Цель: построить маленькую иерархию и различить наследование и две независимые записи.
Математика: ассоциативность, нейтральный элемент, левый и правый обратные.
Lean: Structures №88; class, instance, квадратные скобки.
extends добавляет поля родителя и регистрирует проекцию как экземпляр.
Два пути к общему предку в ToyMonoid ниже имеют одно и то же поле op.
В BadBundle они хранятся независимо: равенство операций не следует из конструкции.
Локальная нотация ⋄ действует только внутри этого файла/namespace.
export создаёт короткие имена для полей; #synth показывает найденный экземпляр.
@[class] structure лишь помечает структуру классом; class также делает self в полях
неявным аргументом экземпляра. Обычно используй class.

Сначала выполни примеры. Для каждого задания напиши своё прочтение условия,
затем собственную сигнатуру и доказательство/определение. Все условия указаны явно.
Автоматизация разрешена; не подменяй требуемую конструкцию другой с тем же типом.
Файлы независимы: незаконченные задания предыдущего урока не нужны для импорта.
-/

class Operation (α : Type*) where
  op : α → α → α
local infixl:70 " ⋄ " => Operation.op
class Associative (α : Type*) extends Operation α where
  assoc : ∀ a b c : α, (a ⋄ b) ⋄ c = a ⋄ (b ⋄ c)
class Unital (α : Type*) extends Operation α where
  unit : α
  left_unit : ∀ a, op unit a = a
  right_unit : ∀ a, op a unit = a
class ToyMonoid (α : Type*) extends Associative α, Unital α
structure BadBundle (α : Type*) where
  assocPart : Associative α
  unitPart : Unital α
export Associative (assoc)

#check ToyMonoid.mk
#check ToyMonoid.toAssociative
#check ToyMonoid.toUnital

example {α : Type*} [ToyMonoid α] :
    (ToyMonoid.toAssociative.toOperation.op : α → α → α) =
      ToyMonoid.toUnital.toOperation.op := rfl

example {α : Type*} [ToyMonoid α] (a b : α) :
    (a ⋄ Unital.unit) ⋄ b = a ⋄ b := by
  rw [Unital.right_unit]

-- Экземпляр намеренно именованный; сложение и 0 здесь играют роли op и unit.
instance natToy : ToyMonoid ℕ where
  op := (· + ·)
  assoc := Nat.add_assoc
  unit := 0
  left_unit := Nat.zero_add
  right_unit := Nat.add_zero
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

end DrillLean.Hierarchies.Lesson92
