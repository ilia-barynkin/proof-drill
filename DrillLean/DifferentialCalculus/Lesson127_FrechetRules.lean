import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.DifferentialCalculus.Lesson127

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-!
Урок 127. Цепное правило для операторов

Цель: вычислить производную композиции между нормированными пространствами.
Перед началом: №126; композиция линейных операторов S.comp T; произведение типов F × G.

Производная суммы — сумма операторов; производная композиции g ∘ f
равна M.comp L. Точка для производной внешней функции — f x.
L.prod M : E →L[ℝ] F × G объединяет два оператора с общим источником.
Не перепутай тип произведения пространств с умножением скаляров.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check HasFDerivAt.add
#check HasFDerivAt.comp
#check HasFDerivAt.prodMk
#check ContinuousLinearMap.hasFDerivAt

example (L : E →L[ℝ] F) (x : E) : fderiv ℝ L x = L :=
  L.hasFDerivAt.fderiv

example (L : E →L[ℝ] F) (M : F →L[ℝ] G) (x : E) :
    (M.comp L) x = M (L x) := rfl

/- 1. sum_derivative

Параметры и условия:
  {f g : E → F} {L M : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f L x) (hg : HasFDerivAt g M x)
Цель:
  HasFDerivAt (fun y ↦ f y + g y) (L + M) x

-/
-- Моё прочтение:
-- Здесь напиши theorem sum_derivative и доказательство.

/- 2. composition_derivative

Параметры и условия:
  {f : E → F} {g : F → G} {L : E →L[ℝ] F} {M : F →L[ℝ] G} {x : E} (hf : HasFDerivAt f L x) (hg : HasFDerivAt g M (f x))
Цель:
  HasFDerivAt (fun y ↦ g (f y)) (M.comp L) x

-/
-- Моё прочтение:
-- Здесь напиши theorem composition_derivative и доказательство.

/- 3. pair_derivative

Параметры и условия:
  {f : E → F} {g : E → G} {L : E →L[ℝ] F} {M : E →L[ℝ] G} {x : E} (hf : HasFDerivAt f L x) (hg : HasFDerivAt g M x)
Цель:
  HasFDerivAt (fun y ↦ (f y, g y)) (L.prod M) x

-/
-- Моё прочтение:
-- Здесь напиши theorem pair_derivative и доказательство.

/- 4. composition_fderiv

Параметры и условия:
  {f : E → F} {g : F → G} {L : E →L[ℝ] F} {M : F →L[ℝ] G} {x : E} (hf : HasFDerivAt f L x) (hg : HasFDerivAt g M (f x))
Цель:
  fderiv ℝ (fun y ↦ g (f y)) x = M.comp L
Можно использовать composition_derivative.
-/
-- Моё прочтение:
-- Здесь напиши theorem composition_fderiv и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Восстанови типы L и M и порядок их композиции.
Повтори sin_of_cube из №122 в скалярной записи.
-/

end DrillLean.DifferentialCalculus.Lesson127
