import Mathlib

set_option autoImplicit false

namespace DrillLean.Basics.Lesson61

/-!
Урок 61. Делимость как порядок и свидетель

Цель: Собрать делимость суммы и охарактеризовать gcd/lcm через делимость.
Перед началом: Lesson58; натуральные числа, делимость, gcd и lcm.
Источник: Mathematics in Lean, 2.4 More on Order and Divisibility.

`a ∣ b` означает `∃ k, b = a * k`. В символе делимости порядок аргументов существенен.
`dvd_trans` склеивает цепочку, `dvd_add` — два слагаемых.
В ℕ антисимметрия делимости даёт равенство; это не утверждение для всех колец.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/



#check dvd_trans
#check dvd_add
#check Nat.dvd_gcd
#check Nat.gcd_dvd_left
#check Nat.gcd_dvd_right
#check Nat.lcm_dvd
#check Nat.dvd_antisymm

example (a b c : ℕ) (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  exact dvd_trans hab hbc
example (a : ℕ) : a ∣ a * 7 := by
  exact ⟨7, rfl⟩

/- 1. sum_multiples
Дано:
  (a b c : ℕ) (hab : a ∣ b) (hac : a ∣ c)
Докажи:
  a ∣ b+c

-/
-- Моё прочтение:
-- Здесь напиши theorem sum_multiples со своими параметрами и доказательством.

/- 2. gcd_symmetry
Дано:
  (a b : ℕ)
Докажи:
  Nat.gcd a b = Nat.gcd b a
Докажи через делимость в обе стороны: цель — универсальное свойство gcd.
-/
-- Моё прочтение:
-- Здесь напиши theorem gcd_symmetry со своими параметрами и доказательством.

/- 3. lcm_bound
Дано:
  (a b c : ℕ) (hac : a ∣ c) (hbc : b ∣ c)
Докажи:
  Nat.lcm a b ∣ c

-/
-- Моё прочтение:
-- Здесь напиши theorem lcm_bound со своими параметрами и доказательством.

/- 4. gcd_of_multiple
Дано:
  (a b : ℕ) (h : a ∣ b)
Докажи:
  Nat.gcd a b = a

-/
-- Моё прочтение:
-- Здесь напиши theorem gcd_of_multiple со своими параметрами и доказательством.

/- Проверка по памяти.
Восстанови смысл a ∣ b вместе с равенством для свидетеля.
Через три дня повтори Lesson60.max_symmetry и сравни с gcd_symmetry.
-/

end DrillLean.Basics.Lesson61
