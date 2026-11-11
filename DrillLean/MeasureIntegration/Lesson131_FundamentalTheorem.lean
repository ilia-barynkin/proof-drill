import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.MeasureIntegration.Lesson131


/-!
Урок 131. Две части основной теоремы анализа

Цель: проверить, что интегрирование и дифференцирование обращают друг друга.
Перед началом: №122 и №130; разница между HasDerivAt и deriv; IntervalIntegrable.

Первая часть: первообразная F(u)=∫ x in a..u, f x имеет производную f b
в b при непрерывности f. Вторая: если задана производная fprime первообразной f
на [[a,b]] и fprime интегрируема, то её интеграл равен f b - f a.
Это применения готовых теорем; доказательство через разбиения не требуется.
StronglyMeasurableAtFilter — локальное условие измеримости;
Continuous.stronglyMeasurableAtFilter закрывает его в первом примере.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check intervalIntegral.integral_hasStrictDerivAt_right
#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check Continuous.stronglyMeasurableAtFilter

example (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    HasStrictDerivAt (fun u ↦ ∫ x in a..u, f x) (f b) b := by
  exact intervalIntegral.integral_hasStrictDerivAt_right
    (hf.intervalIntegrable a b) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

example (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

/- 1. primitive_has_derivative

Параметры и условия:
  (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ)
Цель:
  HasDerivAt (fun u ↦ ∫ x in a..u, f x) (f b) b

-/
-- Моё прочтение:
-- Здесь напиши theorem primitive_has_derivative и доказательство.

/- 2. primitive_deriv

Параметры и условия:
  (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ)
Цель:
  deriv (fun u ↦ ∫ x in a..u, f x) b = f b
Можно использовать primitive_has_derivative.
-/
-- Моё прочтение:
-- Здесь напиши theorem primitive_deriv и доказательство.

/- 3. integrate_derivative

Параметры и условия:
  {f fprime : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ [[a, b]], HasDerivAt f (fprime x) x) (hi : IntervalIntegrable fprime volume a b)
Цель:
  (∫ x in a..b, fprime x) = f b - f a

-/
-- Моё прочтение:
-- Здесь напиши theorem integrate_derivative и доказательство.

/- 4. integrate_twice_identity

Параметры и условия:
  (a b : ℝ)
Цель:
  (∫ x in a..b, 2 * x) = b ^ 2 - a ^ 2
Синтез: применить вторую часть к первообразной x ↦ x^2.
-/
-- Моё прочтение:
-- Здесь напиши theorem integrate_twice_identity и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Какое условие относится к первообразной, какое — к её производной?
Через три дня восстанови sin_of_cube (№122) и primitive_deriv.
-/

end DrillLean.MeasureIntegration.Lesson131
