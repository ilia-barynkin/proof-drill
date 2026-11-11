import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.MeasureIntegration.Lesson137

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-!
Урок 137. Замена переменной и якобиан

Цель: получить формулу замены переменной и её случай с единичным якобианом.
Перед началом: №126–129 и №134–136; определитель линейного эндоморфизма; конечномерность; InjOn.

BorelSpace E связывает сигма-алгебру с топологией. μ.IsAddHaarMeasure
означает меру Хаара на аддитивной группе E; здесь используется
конечномерное вещественное пространство. fprime x : E →L[ℝ] E — производная,
а (fprime x).det — её определитель. Множитель |det| учитывает изменение
объёма и не зависит от ориентации. В формуле есть инъективность на s.
Из общей HasFDerivAt получается HasFDerivWithinAt на любом s.
Утверждение применяется как готовая общая теорема; его доказательство
через локальные оценки меры не входит в задания.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check ContinuousLinearMap.det
#check MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
#check HasFDerivAt.hasFDerivWithinAt
#check MeasureTheory.setIntegral_congr_fun

example : |(-1 : ℝ)| = 1 := by norm_num

example {f : E → E} {L : E →L[ℝ] E} {x : E} (s : Set E)
    (h : HasFDerivAt f L x) : HasFDerivWithinAt f L s x :=
  h.hasFDerivWithinAt

/- 1. change_variables

Параметры и условия:
  {s : Set E} {f : E → E} {fprime : E → E →L[ℝ] E} (hs : MeasurableSet s) (hf : ∀ x ∈ s, HasFDerivWithinAt f (fprime x) s x) (hi : InjOn f s) (g : E → F)
Цель:
  (∫ y in f '' s, g y ∂μ) = ∫ x in s, |(fprime x).det| • g (f x) ∂μ

-/
-- Моё прочтение:
-- Здесь напиши theorem change_variables и доказательство.

/- 2. unit_jacobian

Параметры и условия:
  {s : Set E} {f : E → E} {fprime : E → E →L[ℝ] E} (hs : MeasurableSet s) (hf : ∀ x ∈ s, HasFDerivWithinAt f (fprime x) s x) (hi : InjOn f s) (hdet : ∀ x ∈ s, |(fprime x).det| = 1) (g : E → F)
Цель:
  (∫ y in f '' s, g y ∂μ) = ∫ x in s, g (f x) ∂μ
Можно использовать change_variables.
-/
-- Моё прочтение:
-- Здесь напиши theorem unit_jacobian и доказательство.

/- 3. negative_unit_jacobian

Параметры и условия:
  {s : Set E} {f : E → E} {fprime : E → E →L[ℝ] E} (hs : MeasurableSet s) (hf : ∀ x ∈ s, HasFDerivWithinAt f (fprime x) s x) (hi : InjOn f s) (hdet : ∀ x ∈ s, (fprime x).det = -1) (g : E → F)
Цель:
  (∫ y in f '' s, g y ∂μ) = ∫ x in s, g (f x) ∂μ
Проверь роль абсолютного значения при смене ориентации.
-/
-- Моё прочтение:
-- Здесь напиши theorem negative_unit_jacobian и доказательство.

/- 4. global_derivative_substitution

Параметры и условия:
  {s : Set E} {f : E → E} {fprime : E → E →L[ℝ] E} (hs : MeasurableSet s) (hf : ∀ x, HasFDerivAt f (fprime x) x) (hi : InjOn f s) (g : E → F)
Цель:
  (∫ y in f '' s, g y ∂μ) = ∫ x in s, |(fprime x).det| • g (f x) ∂μ
Синтез: адаптируй обычную производную к области интегрирования.
-/
-- Моё прочтение:
-- Здесь напиши theorem global_derivative_substitution и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Почему здесь |det|, а не det? Где нужна инъективность?
Через две недели сравни условия этой теоремы и local_inverse_package из №129.
-/

end DrillLean.MeasureIntegration.Lesson137
