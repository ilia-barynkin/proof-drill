import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.DifferentialCalculus.Lesson123


/-!
Урок 123. Ролль и теорема о среднем

Цель: оценить приращение функции через верхнюю границу производной.
Перед началом: №122; Icc, Ioo; непрерывность на отрезке; DifferentiableOn; nlinarith.

IsLocalMin f a — локальный минимум в a. Для Ролля в библиотечной форме
через deriv дифференцируемость не нужна: в плохой точке deriv = 0.
Теорема о среднем требует DifferentiableOn ℝ f (Ioo a b).
Она даёт c внутри интервала и равенство deriv f c = (f b - f a)/(b-a).

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check IsLocalMin.deriv_eq_zero
#check exists_deriv_eq_zero
#check exists_deriv_eq_slope

example {f : ℝ → ℝ} {a : ℝ} (h : IsLocalMin f a) : deriv f a = 0 := by
  exact h.deriv_eq_zero

example {a b : ℝ} (h : a < b) : 0 < b - a := by linarith

/- 1. rolle_point

Параметры и условия:
  {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b)) (heq : f a = f b)
Цель:
  ∃ c ∈ Ioo a b, deriv f c = 0

-/
-- Моё прочтение:
-- Здесь напиши theorem rolle_point и доказательство.

/- 2. mean_value_point

Параметры и условия:
  (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
Цель:
  ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a)

-/
-- Моё прочтение:
-- Здесь напиши theorem mean_value_point и доказательство.

/- 3. zero_derivative_endpoints

Параметры и условия:
  (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b)) (hz : ∀ x ∈ Ioo a b, deriv f x = 0)
Цель:
  f b = f a
Можно использовать mean_value_point.
-/
-- Моё прочтение:
-- Здесь напиши theorem zero_derivative_endpoints и доказательство.

/- 4. increment_upper_bound

Параметры и условия:
  (f : ℝ → ℝ) {a b M : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b)) (hM : ∀ x ∈ Ioo a b, deriv f x ≤ M)
Цель:
  f b - f a ≤ M * (b - a)
Синтез: можно использовать mean_value_point.
-/
-- Моё прочтение:
-- Здесь напиши theorem increment_upper_bound и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Почему условия двух теорем различаются?
Вспомни без примера: где требуется a < b?
-/

end DrillLean.DifferentialCalculus.Lesson123
