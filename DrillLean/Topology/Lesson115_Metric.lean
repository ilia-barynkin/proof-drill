import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.Topology.Lesson115

/-!
Урок 115. Метрика, шары и ε–δ
Источник: Mathematics in Lean, 11.2 Metric spaces.

Предпосылки: №113–114, вещественные неравенства.
MetricSpace X задаёт dist : X → X → ℝ, симметрию, неотрицательность,
разделение точек и неравенство треугольника.
PseudoMetricSpace может иметь разные точки на расстоянии ноль;
EMetricSpace допускает бесконечное расстояние (ENNReal),
PseudoEMetricSpace объединяет оба ослабления.
Metric.ball a r = {x | dist x a < r}, closedBall использует ≤.
ContinuousAt фиксирует точку; Continuous требует непрерывности в каждой точке.
В ε–δ определении δ выбирается после x и ε; в равномерной непрерывности — только после ε.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

#check Metric.continuous_iff
#check Metric.continuousAt_iff
#check Metric.isOpen_iff
#check Metric.mem_closure_iff
#check Metric.nhds_basis_ball
#check Metric.nhds_basis_closedBall

example {X : Type*} [MetricSpace X] {u : ℕ → X} {a : X} :
    Tendsto u atTop (𝓝 a) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (u n) a < ε :=
  Metric.tendsto_atTop

example {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) :
    Continuous (fun p : X × X => dist (f p.1) (f p.2)) :=
  (hf.comp continuous_fst).dist (hf.comp continuous_snd)

example {X : Type*} [MetricSpace X] (a : X) (r : ℝ) (hr : 0 < r) :
    a ∈ Metric.ball a r := Metric.mem_ball_self hr

/- 1. ball_monotone
Дано:
  {X : Type*} [MetricSpace X] (a : X) {r R : ℝ} (hrR : r ≤ R)
Докажи:
  Metric.ball a r ⊆ Metric.ball a R

-/
-- Моё прочтение:
-- Здесь напиши theorem ball_monotone и доказательство.

/- 2. zero_ball
Дано:
  {X : Type*} [MetricSpace X] (a : X)
Докажи:
  Metric.ball a 0 = ∅
Объясни, почему условие r>0 в примере нельзя убрать.
-/
-- Моё прочтение:
-- Здесь напиши theorem zero_ball и доказательство.

/- 3. polynomial_composition
Дано:
  {X : Type*} [MetricSpace X] {f : ℝ → X} (hf : Continuous f)
Докажи:
  Continuous (fun x : ℝ => f (x ^ 2 + x))

-/
-- Моё прочтение:
-- Здесь напиши theorem polynomial_composition и доказательство.

/- 4. metric_closure_from_limit
Дано:
  {X : Type*} [MetricSpace X] {u : ℕ → X} {a : X} {s : Set X} (hu : Tendsto u atTop (𝓝 a)) (hs : ∀ n, u n ∈ s)
Докажи:
  a ∈ closure s
Первый проход — ε и Metric.mem_closure_iff, без готовой леммы о замыкании.
-/
-- Моё прочтение:
-- Здесь напиши theorem metric_closure_from_limit и доказательство.

/- По памяти: Закрой файл: выпиши все кванторы Metric.tendsto_atTop и Metric.continuousAt_iff. -/

end DrillLean.Topology.Lesson115
