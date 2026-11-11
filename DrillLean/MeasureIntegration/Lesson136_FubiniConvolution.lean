import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.MeasureIntegration.Lesson136

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
open Convolution

/-!
Урок 136. Произведение мер и свёртка

Цель: перевести интеграл на произведении в повторный и распознать свёртку.
Перед началом: №134; произведение типов; μ.prod ν; σ-конечность; билинейная форма.

SigmaFinite μ означает покрытие пространства счётным семейством
множеств конечной меры. Для Фубини нужна интегрируемость на произведении,
а не только существование отдельных внутренних интегралов.
L : E →L[ℝ] F →L[ℝ] G — непрерывная билинейная операция в каррированной
записи. Обобщённая свёртка интегрирует L (f t) (g (x-t)).
Для ℝ с обычным умножением пишем f ⋆ g. Определение не гарантирует
интегрируемости. Фубини применяется как готовая теорема.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check MeasureTheory.integral_prod
#check MeasureTheory.integral_integral_swap
#check MeasureTheory.convolution

example (f g : ℝ → ℝ) : f ⋆ g = fun x ↦ ∫ t, f t * g (x - t) := rfl

example {β : Type*} (f : α × β → E) (x : α) (y : β) :
    Function.uncurry (fun x y ↦ f (x, y)) (x, y) = f (x, y) := rfl

/- 1. product_integral

Параметры и условия:
  {β : Type*} [MeasurableSpace β] {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] (f : α × β → E) (hf : Integrable f (μ.prod ν))
Цель:
  (∫ z, f z ∂μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ

-/
-- Моё прочтение:
-- Здесь напиши theorem product_integral и доказательство.

/- 2. swap_integrals

Параметры и условия:
  {β : Type*} [MeasurableSpace β] {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] (f : α → β → E) (hf : Integrable (Function.uncurry f) (μ.prod ν))
Цель:
  (∫ x, ∫ y, f x y ∂ν ∂μ) = ∫ y, ∫ x, f x y ∂μ ∂ν

-/
-- Моё прочтение:
-- Здесь напиши theorem swap_integrals и доказательство.

/- 3. scalar_convolution_at

Параметры и условия:
  (f g : ℝ → ℝ) (x : ℝ)
Цель:
  (f ⋆ g) x = ∫ t, f t * g (x - t)

-/
-- Моё прочтение:
-- Здесь напиши theorem scalar_convolution_at и доказательство.

/- 4. bilinear_convolution_at

Параметры и условия:
  {H F G : Type*} [MeasurableSpace H] [Sub H] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (f : H → E) (g : H → F) (L : E →L[ℝ] F →L[ℝ] G) (ν : Measure H) (x : H)
Цель:
  (f ⋆[L, ν] g) x = ∫ t, L (f t) (g (x - t)) ∂ν

-/
-- Моё прочтение:
-- Здесь напиши theorem bilinear_convolution_at и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Сформулируй условие Фубини на f целиком.
Какой тип имеет L (f t), прежде чем применить его к g (x-t)?
-/

end DrillLean.MeasureIntegration.Lesson136
