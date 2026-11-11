import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.DifferentialCalculus.Lesson129

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [CompleteSpace E]

/-!
Урок 129. Локальная обратная функция

Цель: собрать существование локальной обратной и формулу её производной.
Перед началом: №128; E ≃L[ℝ] F; полнота E; eventually и объединение условий фильтра.

Производная задана непрерывным линейным изоморфизмом L.
h.localInverse f L a — тотальная функция F → E, обратная лишь локально.
Её локальные свойства выражены ∀ᶠ x in 𝓝 a, ... . Нельзя превращать
это в ∀ x без дополнительных условий. Здесь применяется готовая
теорема об обратной функции, а её аналитическое доказательство не восстанавливается.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check HasStrictFDerivAt.localInverse
#check HasStrictFDerivAt.eventually_left_inverse
#check HasStrictFDerivAt.eventually_right_inverse
#check HasStrictFDerivAt.to_localInverse

example {f : E → F} {L : E ≃L[ℝ] F} {a : E}
    (h : HasStrictFDerivAt f (L : E →L[ℝ] F) a) :
    h.localInverse f L a (f a) = a := h.localInverse_apply_image

example {f : E → F} {L : E ≃L[ℝ] F} {a : E}
    (h : HasStrictFDerivAt f (L : E →L[ℝ] F) a) :
    ContinuousAt (h.localInverse f L a) (f a) := h.localInverse_continuousAt

/- 1. left_inverse_near

Параметры и условия:
  {f : E → F} {L : E ≃L[ℝ] F} {a : E} (h : HasStrictFDerivAt f (L : E →L[ℝ] F) a)
Цель:
  ∀ᶠ x in 𝓝 a, h.localInverse f L a (f x) = x

-/
-- Моё прочтение:
-- Здесь напиши theorem left_inverse_near и доказательство.

/- 2. right_inverse_near

Параметры и условия:
  {f : E → F} {L : E ≃L[ℝ] F} {a : E} (h : HasStrictFDerivAt f (L : E →L[ℝ] F) a)
Цель:
  ∀ᶠ y in 𝓝 (f a), f (h.localInverse f L a y) = y

-/
-- Моё прочтение:
-- Здесь напиши theorem right_inverse_near и доказательство.

/- 3. inverse_derivative

Параметры и условия:
  {f : E → F} {L : E ≃L[ℝ] F} {a : E} (h : HasStrictFDerivAt f (L : E →L[ℝ] F) a)
Цель:
  HasStrictFDerivAt (h.localInverse f L a) (L.symm : F →L[ℝ] E) (f a)

-/
-- Моё прочтение:
-- Здесь напиши theorem inverse_derivative и доказательство.

/- 4. local_inverse_package

Параметры и условия:
  {f : E → F} {L : E ≃L[ℝ] F} {a : E} (h : HasStrictFDerivAt f (L : E →L[ℝ] F) a)
Цель:
  ∃ g : F → E, (∀ᶠ x in 𝓝 a, g (f x) = x) ∧ (∀ᶠ y in 𝓝 (f a), f (g y) = y) ∧ HasStrictFDerivAt g (L.symm : F →L[ℝ] E) (f a)
Синтез: разрешено использовать три предыдущих результата.
-/
-- Моё прочтение:
-- Здесь напиши theorem local_inverse_package и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Где живут исходная точка a и точка f a?
Через две недели сформулируй local_inverse_package по-русски со всеми условиями.
-/

end DrillLean.DifferentialCalculus.Lesson129
