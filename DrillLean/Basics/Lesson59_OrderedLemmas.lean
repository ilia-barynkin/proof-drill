import Mathlib

set_option autoImplicit false

namespace DrillLean.Basics.Lesson59

/-!
Урок 59. Применение теорем к неравенствам

Цель: Собрать сложное неравенство из монотонности и арифметических оценок.
Перед началом: Lesson57; порядок на ℝ, экспонента и логарифм.
Источник: Mathematics in Lean, 2.3 Using Theorems and Lemmas.

`exact` закрывает цель готовым термом, `apply` оставляет предпосылки.
`h.mp` и `h.mpr` выбирают направление эквивалентности.
`linarith` объединяет линейные неравенства; `nlinarith` использует полиномиальную арифметику.
Монотонность log требует положительности первого аргумента: это реальное условие теоремы.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/



#check le_trans
#check lt_of_le_of_lt
#check Real.exp_le_exp
#check Real.exp_pos
#check Real.log_le_log
#check sq_nonneg

example (x y z : ℝ) (hxy : x ≤ y) (hyz : y < z) : x < z := by
  exact lt_of_le_of_lt hxy hyz
example (x y : ℝ) (h : x ≤ y) : Real.exp x + 2 ≤ Real.exp y + 2 := by
  have he : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr h
  linarith

/- 1. mixed_chain
Дано:
  (a b c d : ℝ) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
Докажи:
  a < d

-/
-- Моё прочтение:
-- Здесь напиши theorem mixed_chain со своими параметрами и доказательством.

/- 2. log_shift
Дано:
  (x y : ℝ) (h : x ≤ y)
Докажи:
  Real.log (2 + Real.exp x) ≤ Real.log (2 + Real.exp y)

-/
-- Моё прочтение:
-- Здесь напиши theorem log_shift со своими параметрами и доказательством.

/- 3. weighted_square
Дано:
  (x y : ℝ)
Докажи:
  4*x*y ≤ x^2 + 4*y^2

-/
-- Моё прочтение:
-- Здесь напиши theorem weighted_square со своими параметрами и доказательством.

/- 4. exp_reverse
Дано:
  (x y c : ℝ) (h : x ≤ y)
Докажи:
  c - Real.exp y ≤ c - Real.exp x

-/
-- Моё прочтение:
-- Здесь напиши theorem exp_reverse со своими параметрами и доказательством.

/- Проверка по памяти.
Восстанови направление `.mpr` для exp_le_exp и условие log_le_log.
Через три дня повтори Lesson57.square_shift.
-/

end DrillLean.Basics.Lesson59
