import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.DifferentialCalculus.Lesson125

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [CompleteSpace E]

/-!
Урок 125. От поточечной к равномерной ограниченности

Цель: восстановить доказательство Банаха–Штейнгауза через теорему Бэра.
Перед началом: №124; замкнутые множества, внутренность, счётные объединения; теорема Бэра
для полного метрического пространства. Обозначения Metric.ball и Set.iInter.

Фиксируем полное E и семейство g : ι → E →L[ℝ] F. Вводим
level g n = ⋂ i, {x | ‖g i x‖ ≤ n}. Поточечная ограниченность означает
∀ x, ∃ C, ∀ i, ‖g i x‖ ≤ C; константа C зависит от x.
Теорема Бэра даёт шар внутри одного уровня. Разность двух точек шара
и линейность превращают локальную оценку в оценку нормы оператора.
Первые три результата разрешено переиспользовать в четвёртом. Это
реконструкция доказательства; banach_steinhaus оставь для проверки результата.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check isClosed_iInter
#check exists_nat_ge
#check nonempty_interior_of_iUnion_of_closed
#check ContinuousLinearMap.opNorm_le_of_shell

def level {ι : Type*} (g : ι → E →L[ℝ] F) (n : ℕ) : Set E :=
  ⋂ i, {x | ‖g i x‖ ≤ n}

example {ι : Type*} (g : ι → E →L[ℝ] F) (n : ℕ) (x : E) :
    x ∈ level g n ↔ ∀ i, ‖g i x‖ ≤ n := by
  simp [level]

example (r : ℝ) (hr : 0 < r) (x : E) : x ∈ Metric.ball x r :=
  Metric.mem_ball_self hr

/- 1. closed_levels

Параметры и условия:
  {ι : Type*} (g : ι → E →L[ℝ] F) (n : ℕ)
Цель:
  IsClosed (level g n)

-/
-- Моё прочтение:
-- Здесь напиши theorem closed_levels и доказательство.

/- 2. levels_cover

Параметры и условия:
  {ι : Type*} (g : ι → E →L[ℝ] F) (h : ∀ x, ∃ C, ∀ i, ‖g i x‖ ≤ C)
Цель:
  (⋃ n : ℕ, level g n) = univ

-/
-- Моё прочтение:
-- Здесь напиши theorem levels_cover и доказательство.

/- 3. bounded_ball

Параметры и условия:
  {ι : Type*} (g : ι → E →L[ℝ] F) (h : ∀ x, ∃ C, ∀ i, ‖g i x‖ ≤ C)
Цель:
  ∃ n : ℕ, ∃ x : E, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball x r, ∀ i, ‖g i z‖ ≤ n

-/
-- Моё прочтение:
-- Здесь напиши theorem bounded_ball и доказательство.

/- 4. uniform_operator_bound

Параметры и условия:
  {ι : Type*} (g : ι → E →L[ℝ] F) (h : ∀ x, ∃ C, ∀ i, ‖g i x‖ ≤ C)
Цель:
  ∃ C : ℝ, ∀ i, ‖g i‖ ≤ C
Синтез: используй bounded_ball и opNorm_le_of_shell; не вызывай готовую banach_steinhaus.
-/
-- Моё прочтение:
-- Здесь напиши theorem uniform_operator_bound и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Где нужна полнота E? Почему ∃ C ∀ x ∀ i — другое утверждение?
Через неделю восстанови closed_levels и levels_cover без конспекта.
-/

end DrillLean.DifferentialCalculus.Lesson125
