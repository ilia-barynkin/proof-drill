import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.MeasureIntegration.Lesson130


/-!
Урок 130. Ориентированный интеграл по отрезку

Цель: вычислить интеграл простой функции с учётом направления границ.
Перед началом: ℝ, непрерывность, интеграл Римана как математическая мотивация; №122.

∫ x in a..b, f x — ориентированный интеграл: перестановка границ
меняет знак. [[a,b]] = Set.uIcc a b — неориентированный отрезок,
нужный для условий. Для суммы требуется IntervalIntegrable каждой
функции; непрерывность даёт это свойство. Для 1/x нельзя пересекать 0.
Фактическая конструкция в Mathlib использует интеграл Бохнера.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check integral_id
#check integral_one_div
#check intervalIntegral.integral_symm
#check Continuous.intervalIntegrable
#check intervalIntegral.integral_add

example (a b : ℝ) : (∫ x in a..b, x) = (b ^ 2 - a ^ 2) / 2 :=
  integral_id

example (a b c : ℝ) : (∫ _x in a..b, c) = (b - a) * c := by
  simpa using (intervalIntegral.integral_const c : (∫ _x : ℝ in a..b, c) = (b-a) • c)

/- 1. reverse_bounds

Параметры и условия:
  (f : ℝ → ℝ) (a b : ℝ)
Цель:
  (∫ x in b..a, f x) = -(∫ x in a..b, f x)

-/
-- Моё прочтение:
-- Здесь напиши theorem reverse_bounds и доказательство.

/- 2. reciprocal_integral

Параметры и условия:
  {a b : ℝ} (h : (0 : ℝ) ∉ [[a, b]])
Цель:
  (∫ x in a..b, 1 / x) = Real.log (b / a)

-/
-- Моё прочтение:
-- Здесь напиши theorem reciprocal_integral и доказательство.

/- 3. integral_continuous_sum

Параметры и условия:
  (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (a b : ℝ)
Цель:
  (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + (∫ x in a..b, g x)

-/
-- Моё прочтение:
-- Здесь напиши theorem integral_continuous_sum и доказательство.

/- 4. integral_affine

Параметры и условия:
  (a b c : ℝ)
Цель:
  (∫ x in a..b, x + c) = (b ^ 2 - a ^ 2) / 2 + (b - a) * c

-/
-- Моё прочтение:
-- Здесь напиши theorem integral_affine и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Чем различаются a..b и [[a,b]]?
Почему в условии для 1/x недостаточно a ≠ 0 и b ≠ 0?
-/

end DrillLean.MeasureIntegration.Lesson130
