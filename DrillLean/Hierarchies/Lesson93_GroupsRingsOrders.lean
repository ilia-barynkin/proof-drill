import Mathlib

set_option autoImplicit false

namespace DrillLean.Hierarchies.Lesson93

/-!
Урок 93. Группы, кольца и порядок
Источник: Mathematics in Lean, §8.1.
https://leanprover-community.github.io/mathematics_in_lean/C08_Hierarchies.html

Цель: пользоваться наследуемыми законами и видеть мост между двумя нотациями.
Математика: сокращение в группе, распределительность в кольце, частичный порядок.
Lean: урок 92. @[to_additive additive_name] создаёт аддитивный вариант теоремы:
умножение → сложение, 1 → 0, inverse → negation. Это генерация кода, не новая аксиома.
В настоящем mathlib Ring уже включает коммутативность сложения. Источник выводит её
из более слабой учебной записи; самостоятельная проверка этой идеи — задача 4.
MiniOrder хранит ≤, рефлексивность, транзитивность, антисимметричность и строгое
отношение с default-значением. Поле lt_rule обязано связывать строгую и нестрогую части.
Определение defaults позволяет менять реализацию, сохранив закон.

Сначала выполни примеры. Для каждого задания напиши своё прочтение условия,
затем собственную сигнатуру и доказательство/определение. Все условия указаны явно.
Автоматизация разрешена; не подменяй требуемую конструкцию другой с тем же типом.
Файлы независимы: незаконченные задания предыдущего урока не нужны для импорта.
-/

@[to_additive add_reverse_cancel]
theorem mul_reverse_cancel {G : Type*} [Group G] (a b : G) :
    a * b * b⁻¹ = a := by
  exact mul_inv_cancel_right a b

class MiniOrder (α : Type*) where
  le : α → α → Prop
  refl : ∀ a, le a a
  trans : ∀ a b c, le a b → le b c → le a c
  antisymm : ∀ a b, le a b → le b a → a = b
  lt : α → α → Prop := fun a b => le a b ∧ ¬le b a
  lt_rule : ∀ a b, lt a b ↔ le a b ∧ ¬le b a := by intros; rfl

#check add_reverse_cancel
#check mul_left_cancel
#check Nat.mul_le_mul_left
#check MiniOrder.lt_rule

example (a b : ℤ) : a + b + -b = a := add_reverse_cancel a b
example {α : Type*} [MiniOrder α] (a : α) : ¬ MiniOrder.lt a a := by
  rw [MiniOrder.lt_rule]
  exact fun h => h.2 h.1

-- Локальное утверждение о порядке: на ℕ умножение сохраняет ≤.
example (a b c : ℕ) (h : a ≤ b) : c*a ≤ c*b := Nat.mul_le_mul_left c h

/- 1. group_left_cancel
Дано: {G : Type*} [Group G] (a b c : G) (h : a*b = a*c)
Докажи: b = c

-/
-- Моё прочтение:
-- Здесь напиши theorem group_left_cancel с собственной сигнатурой.

/- 2. natural_order_instance
Дано: дополнительных параметров нет.
Построй объект типа: MiniOrder ℕ
le должно быть обычным ≤; lt оставь значением по умолчанию.
-/
-- Моё прочтение:
-- Здесь напиши def natural_order_instance с собственной сигнатурой.

/- 3. ring_expansion
Дано: {R : Type*} [Ring R] (a b c : R)
Докажи: (a+b)*c = a*c+b*c

-/
-- Моё прочтение:
-- Здесь напиши theorem ring_expansion с собственной сигнатурой.

/- 4. commutativity_from_distributivity
Дано: {A : Type*} [AddGroup A] (mul : A → A → A) (e : A) (left : ∀ a, mul e a = a) (right : ∀ a, mul a e = a) (ld : ∀ a b c, mul a (b+c) = mul a b + mul a c) (rd : ∀ a b c, mul (a+b) c = mul a c + mul b c) (a b : A)
Докажи: a+b = b+a
Здесь AddGroup не предполагает коммутативности! Разложи одно выражение двумя способами; это подготовленный математический приём, не использование ring.
-/
-- Моё прочтение:
-- Здесь напиши theorem commutativity_from_distributivity с собственной сигнатурой.

/- Проверка по памяти. Вспомни без файла №92 left_right_inverse_unique. Почему ring недоступен в задаче 4? Какой дополнительный закон отличает PartialOrder от Preorder? -/

end DrillLean.Hierarchies.Lesson93
