import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.DifferentialCalculus.Lesson126

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-!
Урок 126. Малое o и линейное приближение

Цель: прочитать производную Фреше как оценку остатка малым o.
Перед началом: №124; фильтр 𝓝 x и eventually (∀ᶠ); базовые оценки нормы.

IsBigOWith C l f g — eventual-оценка ‖f x‖ ≤ C * ‖g x‖.
f =O[l] g разрешает некоторую константу; f =o[l] g требует любую
положительную константу. HasFDerivAt f L x означает, что остаток
f y - f x - L (y-x) есть o(y-x). L — непрерывный линейный оператор.
Открытый namespace Asymptotics включает обозначения =O и =o.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check Asymptotics.isBigOWith_iff
#check Asymptotics.isBigO_iff_isBigOWith
#check Asymptotics.isLittleO_iff_forall_isBigOWith
#check hasFDerivAt_iff_isLittleO
#check HasFDerivAt.fderiv

example (T : E →L[ℝ] F) (x : E) : HasFDerivAt T T x := T.hasFDerivAt

example (f g : E → F) (l : Filter E) :
    f ~[l] g ↔ (f - g) =o[l] g := Iff.rfl

/- 1. bigO_from_bound

Параметры и условия:
  {C : ℝ} {l : Filter E} {f g : E → F} (h : ∀ᶠ x in l, ‖f x‖ ≤ C * ‖g x‖)
Цель:
  f =O[l] g

-/
-- Моё прочтение:
-- Здесь напиши theorem bigO_from_bound и доказательство.

/- 2. littleO_each_constant

Параметры и условия:
  {l : Filter E} {f g : E → F} (h : f =o[l] g) {C : ℝ} (hC : 0 < C)
Цель:
  ∀ᶠ x in l, ‖f x‖ ≤ C * ‖g x‖

-/
-- Моё прочтение:
-- Здесь напиши theorem littleO_each_constant и доказательство.

/- 3. derivative_from_remainder

Параметры и условия:
  (f : E → F) (L : E →L[ℝ] F) (x : E) (h : (fun y ↦ f y - f x - L (y - x)) =o[𝓝 x] (fun y ↦ y - x))
Цель:
  HasFDerivAt f L x

-/
-- Моё прочтение:
-- Здесь напиши theorem derivative_from_remainder и доказательство.

/- 4. recover_operator

Параметры и условия:
  (f : E → F) (L : E →L[ℝ] F) (x : E) (h : HasFDerivAt f L x)
Цель:
  DifferentiableAt ℝ f x ∧ fderiv ℝ f x = L

-/
-- Моё прочтение:
-- Здесь напиши theorem recover_operator и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Напиши порядок кванторов для большого O и малого o.
Почему остаток сравнивается с y-x, а не с y?
-/

end DrillLean.DifferentialCalculus.Lesson126
