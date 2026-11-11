import Mathlib

set_option autoImplicit false

namespace DrillLean.Logic.Lesson68

/-!
Урок 68. Совместные условия и эквивалентность

Цель: Доказать эквивалентность, сохранив все условия обеих сторон.
Перед началом: Lesson67; ∧, квадрат и модуль.
Источник: Mathematics in Lean, 3.4 Conjunction and Iff.

`constructor` для ∧ создаёт две цели, для ↔ — два направления.
`h.1`, `h.2` извлекают компоненты; `rcases h with ⟨ha, hb⟩` даёт имена.
`rw [abs_lt]` меняет |x| < r на -r < x ∧ x < r.
`nlinarith [sq_nonneg y]` использует неотрицательность квадрата, которая не следует из одной линейной арифметики.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/



#check And.intro
#check Iff.intro
#check abs_lt
#check Nat.dvd_gcd_iff
#check lt_iff_le_and_ne
#check sq_nonneg

example (x y : ℝ) (h : x < y) : x ≤ y ∧ x ≠ y := by
  exact ⟨le_of_lt h, ne_of_lt h⟩
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  exact ⟨h.2, h.1⟩

/- 1. square_sum_zero
Дано:
  (x y : ℝ)
Докажи:
  x^2 + y^2 = 0 ↔ x=0 ∧ y=0

-/
-- Моё прочтение:
-- Здесь напиши theorem square_sum_zero со своими параметрами и доказательством.

/- 2. absolute_interval
Дано:
  (x : ℝ)
Докажи:
  |x-2| < 4 ↔ -2 < x ∧ x < 6

-/
-- Моё прочтение:
-- Здесь напиши theorem absolute_interval со своими параметрами и доказательством.

/- 3. common_divisor
Дано:
  (d a b : ℕ)
Докажи:
  d ∣ Nat.gcd a b ↔ d ∣ a ∧ d ∣ b

-/
-- Моё прочтение:
-- Здесь напиши theorem common_divisor со своими параметрами и доказательством.

/- 4. strict_order_iff
Дано:
  {α : Type*} [PartialOrder α] (a b : α)
Докажи:
  a < b ↔ a ≤ b ∧ a ≠ b
Восстанови доказательство через lt_iff_le_not_ge и антисимметрию, затем сравни с готовой леммой.
-/
-- Моё прочтение:
-- Здесь напиши theorem strict_order_iff со своими параметрами и доказательством.

/- Проверка по памяти.
Почему неотрицательность каждого слагаемого существенна в square_sum_zero?
Через три дня повтори Lesson61.gcd_symmetry, используя common_divisor.
-/

end DrillLean.Logic.Lesson68
