import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.DifferentialCalculus.Lesson124

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-!
Урок 124. Норма непрерывного линейного оператора

Цель: перевести оценку значений оператора в оценку его нормы.
Перед началом: линейные пространства и линейные отображения; метрика; №122.

NormedAddCommGroup задаёт норму и индуцированную метрику. NormedSpace ℝ E
связывает норму со скалярным умножением. E →L[ℝ] F — структура: функция,
линейность и непрерывность. Её можно применять как обычную функцию.
Норма оператора удовлетворяет ‖T x‖ ≤ ‖T‖ * ‖x‖. CompleteSpace означает
полноту; конечномерное пространство над ℝ полно. Над общим полем нужна
также полнота поля; NontriviallyNormedField исключает тривиальную норму.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check norm_smul
#check ContinuousLinearMap.le_opNorm
#check ContinuousLinearMap.opNorm_le_bound
#check FiniteDimensional.complete
#check NormedField.exists_one_lt_norm

example (T : E →L[ℝ] F) : Continuous T := T.cont

example [FiniteDimensional ℝ E] : CompleteSpace E := by infer_instance

example (x y : E) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y

/- 1. norm_scalar

Параметры и условия:
  (a : ℝ) (x : E)
Цель:
  ‖a • x‖ = |a| * ‖x‖

-/
-- Моё прочтение:
-- Здесь напиши theorem norm_scalar и доказательство.

/- 2. linear_affine

Параметры и условия:
  (T : E →L[ℝ] F) (a : ℝ) (x y : E)
Цель:
  T (a • x + y) = a • T x + T y

-/
-- Моё прочтение:
-- Здесь напиши theorem linear_affine и доказательство.

/- 3. operator_bound

Параметры и условия:
  (T : E →L[ℝ] F) {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, ‖T x‖ ≤ M * ‖x‖)
Цель:
  ‖T‖ ≤ M

-/
-- Моё прочтение:
-- Здесь напиши theorem operator_bound и доказательство.

/- 4. bound_composed_values

Параметры и условия:
  (S : F →L[ℝ] G) (T : E →L[ℝ] F) (x : E)
Цель:
  ‖S (T x)‖ ≤ (‖S‖ * ‖T‖) * ‖x‖

-/
-- Моё прочтение:
-- Здесь напиши theorem bound_composed_values и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Какая оценка позволяет доказать ‖T‖ ≤ M?
Какая гипотеза о поле скрыта в примере с конечномерностью?
-/

end DrillLean.DifferentialCalculus.Lesson124
