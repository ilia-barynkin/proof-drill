import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.MeasureIntegration.Lesson134

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-!
Урок 134. Интеграл Бохнера и его соглашения

Цель: пользоваться линейностью и ae-инвариантностью интеграла с верными условиями.
Перед началом: №133; банахово пространство E; скалярное умножение; Integrable.

Integrable f μ включает AEStronglyMeasurable и конечность интеграла
нормы. ∫ x, f x ∂μ — интеграл Бохнера. Если f не интегрируема, он равен 0
по определению. Интеграл по s использует ограничение меры μ.restrict s.
(μ s).toReal переводит конечную меру в ℝ, но ⊤ переводит в 0. Поэтому
формула интеграла константы верна и для бесконечной меры; это не означает
интегрируемости ненулевой константы. В равенстве интегралов по ae-равенству
отдельные гипотезы Integrable не требуются.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check MeasureTheory.integral_add
#check MeasureTheory.setIntegral_const
#check MeasureTheory.integral_congr_ae
#check MeasureTheory.integral_undef
#check ENNReal.toReal_top

example (c : E) (s : Set α) : (∫ _x in s, c ∂μ) = (μ s).toReal • c :=
  setIntegral_const c

example : (⊤ : ℝ≥0∞).toReal = 0 := ENNReal.toReal_top

/- 1. integral_sum

Параметры и условия:
  {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ)
Цель:
  (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + (∫ x, g x ∂μ)

-/
-- Моё прочтение:
-- Здесь напиши theorem integral_sum и доказательство.

/- 2. infinite_measure_constant

Параметры и условия:
  (c : E) (s : Set α) (hs : μ s = ⊤)
Цель:
  (∫ _x in s, c ∂μ) = 0

-/
-- Моё прочтение:
-- Здесь напиши theorem infinite_measure_constant и доказательство.

/- 3. ae_same_integral

Параметры и условия:
  {f g : α → E} (h : f =ᵐ[μ] g)
Цель:
  (∫ x, f x ∂μ) = ∫ x, g x ∂μ

-/
-- Моё прочтение:
-- Здесь напиши theorem ae_same_integral и доказательство.

/- 4. nonintegrable_default

Параметры и условия:
  {f : α → E} (h : ¬ Integrable f μ)
Цель:
  (∫ x, f x ∂μ) = 0
Сопоставь с default_zero из №122: равенство нулю не удостоверяет регулярность.
-/
-- Моё прочтение:
-- Здесь напиши theorem nonintegrable_default и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Объясни, почему «интеграл равен нулю» не равносильно «функция нулевая».
Назови условия integral_sum и сравни с ae_same_integral.
-/

end DrillLean.MeasureIntegration.Lesson134
