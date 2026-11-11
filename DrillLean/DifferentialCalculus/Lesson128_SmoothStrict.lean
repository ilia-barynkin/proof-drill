import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.DifferentialCalculus.Lesson128

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-!
Урок 128. Гладкость и строгая производная

Цель: получить строгую производную из непрерывной дифференцируемости.
Перед началом: №127; натуральные числа с добавленным верхним элементом; порядок 1 ≤ n.

ContDiff ℝ n f кодирует непрерывные производные до порядка n.
iteratedFDeriv ℝ m f x имеет тип E[×m]→L[ℝ] F — непрерывный
мультилинейный оператор. Параметр общего ContDiff: WithTop ℕ∞;
конечные порядки, бесконечная гладкость и аналитический порядок различны.
Для n : ℕ∞ можно использовать contDiff_iff_continuous_differentiable.
Строгая производная контролирует две сближающиеся точки; она сильнее
обычной и готовит теорему об обратной функции. HasFDerivWithinAt
ограничивает подход множеством s; HasFDerivAtFilter задаёт общий фильтр.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check iteratedFDeriv
#check contDiff_iff_continuous_differentiable
#check ContDiff.differentiable
#check ContDiffAt.hasStrictFDerivAt
#check HasFDerivAt.hasFDerivWithinAt

example (m : ℕ) (f : E → F) (x : E) : E[×m]→L[ℝ] F :=
  iteratedFDeriv ℝ m f x

example {f : E → F} {L : E →L[ℝ] F} {x : E}
    (h : HasStrictFDerivAt f L x) : HasFDerivAt f L x := h.hasFDerivAt

/- 1. smooth_continuous

Параметры и условия:
  {f : E → F} {n : WithTop ℕ∞} (h : ContDiff ℝ n f)
Цель:
  Continuous f

-/
-- Моё прочтение:
-- Здесь напиши theorem smooth_continuous и доказательство.

/- 2. smooth_differentiable

Параметры и условия:
  {f : E → F} {n : WithTop ℕ∞} (h : ContDiff ℝ n f) (hn : 1 ≤ n)
Цель:
  Differentiable ℝ f

-/
-- Моё прочтение:
-- Здесь напиши theorem smooth_differentiable и доказательство.

/- 3. smooth_strict

Параметры и условия:
  {f : E → F} {n : WithTop ℕ∞} {x : E} (h : ContDiffAt ℝ n f x) (hn : 1 ≤ n)
Цель:
  HasStrictFDerivAt f (fderiv ℝ f x) x

-/
-- Моё прочтение:
-- Здесь напиши theorem smooth_strict и доказательство.

/- 4. strict_within

Параметры и условия:
  {f : E → F} {L : E →L[ℝ] F} {x : E} (h : HasStrictFDerivAt f L x) (s : Set E)
Цель:
  HasFDerivWithinAt f L s x

-/
-- Моё прочтение:
-- Здесь напиши theorem strict_within и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Какая производная нужна для локального обращения?
Почему ContDiff порядка 0 не даёт Differentiable?
-/

end DrillLean.DifferentialCalculus.Lesson128
