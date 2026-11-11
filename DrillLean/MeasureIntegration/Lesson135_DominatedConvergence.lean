import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.MeasureIntegration.Lesson135

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-!
Урок 135. Предел под знаком интеграла

Цель: собрать условия теоремы Лебега о мажорируемой сходимости.
Перед началом: №134; последовательности и Tendsto atTop (𝓝 ...); ae; AEStronglyMeasurable.

Одна интегрируемая функция bound должна оценивать нормы всех F n почти
всюду. Она не зависит от n. Предел F n x → f x требуется почти всюду,
а не обязательно в каждой точке. Integrable.mono′ (ASCII-имя mono')
позволяет получить интегрируемость из оценки нормы и ae-измеримости.
В заданиях применяется готовая теорема Лебега: её доказательство через
интеграл нормы и предельные оценки здесь не реконструируется.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check MeasureTheory.Integrable.mono'
#check aestronglyMeasurable_of_tendsto_ae
#check MeasureTheory.tendsto_integral_of_dominated_convergence

example {f : α → E} {bound : α → ℝ} (hb : Integrable bound μ)
    (hm : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ bound x) :
    Integrable f μ := hb.mono' hm h

example (f : α → E) (x : α) : Tendsto (fun _n : ℕ ↦ f x) atTop (𝓝 (f x)) :=
  tendsto_const_nhds

/- 1. each_term_integrable

Параметры и условия:
  {F : ℕ → α → E} (bound : α → ℝ) (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hb : Integrable bound μ) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x)
Цель:
  ∀ n, Integrable (F n) μ

-/
-- Моё прочтение:
-- Здесь напиши theorem each_term_integrable и доказательство.

/- 2. limit_ae_measurable

Параметры и условия:
  {F : ℕ → α → E} {f : α → E} (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (f x)))
Цель:
  AEStronglyMeasurable f μ

-/
-- Моё прочтение:
-- Здесь напиши theorem limit_ae_measurable и доказательство.

/- 3. integrals_converge

Параметры и условия:
  {F : ℕ → α → E} {f : α → E} (bound : α → ℝ) (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hb : Integrable bound μ) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (f x)))
Цель:
  Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ))

-/
-- Моё прочтение:
-- Здесь напиши theorem integrals_converge и доказательство.

/- 4. integrals_to_zero

Параметры и условия:
  {F : ℕ → α → E} (bound : α → ℝ) (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hb : Integrable bound μ) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (0 : E)))
Цель:
  Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 (0 : E))
Можно использовать integrals_converge.
-/
-- Моё прочтение:
-- Здесь напиши theorem integrals_to_zero и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Какие две гипотезы имеют форму почти всюду?
Почему свойство ∀ n, Integrable (F n) μ само по себе недостаточно?
-/

end DrillLean.MeasureIntegration.Lesson135
