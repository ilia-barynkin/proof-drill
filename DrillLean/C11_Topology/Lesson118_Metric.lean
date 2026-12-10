import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.C11_Topology.Lesson118

/-!
Урок 118. Метрика, шары и ε–δ
Источник: Mathematics in Lean, 11.2 Metric spaces.

Предпосылки: №116–117 и вещественные неравенства.

[MetricSpace X] предоставляет расстояние dist : X → X → ℝ и его законы:
неотрицательность, симметрию, неравенство треугольника и условие,
что расстояние равно нулю только у совпадающих точек. Псевдометрика
PseudoMetricSpace допускает разные точки на расстоянии ноль. EMetricSpace
использует неотрицательные расширенные числа ENNReal и допускает бесконечное
расстояние; PseudoEMetricSpace допускает оба ослабления.

Открытый шар Metric.ball a r состоит из x с dist x a < r;
замкнутый шар Metric.closedBall a r использует dist x a ≤ r.
Радиус r : ℝ и центр a : X — разные аргументы. Чтобы центр лежал
в открытом шаре, нужен положительный радиус: dist a a = 0 должно быть строго
меньше r. Поэтому в третьем примере hr : 0 < r — существенное условие.

ContinuousAt f a — утверждение о непрерывности в одной фиксированной точке.
Для каждого ε > 0 нужно найти δ > 0, которое гарантирует нужную близость
значений для всех точек ближе δ к a. Выбранное δ может зависеть от a и ε.
Continuous f требует это для каждой точки. При равномерной непрерывности
δ выбирается только после ε и должно работать для всех пар точек сразу.

Фильтр 𝓝 a допускает базисы как открытых, так и замкнутых шаров
положительного радиуса. Замкнутый шар не обязан быть открытым множеством;
он всё равно является окрестностью центра, потому что содержит открытый шар.
Теоремы Metric связывают топологические утверждения с условиями на расстояния.
Они возвращают эквивалентности, направления которых применяются к доказательствам.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

-- continuous_iff раскрывает Continuous f с порядком кванторов:
-- точка b, затем ε > 0, затем δ > 0, затем любая достаточно близкая точка a.
#check Metric.continuous_iff
-- continuousAt_iff даёт то же условие при уже фиксированной точке a;
-- точка не выбирается заново внутри эквивалентности.
#check Metric.continuousAt_iff
-- isOpen_iff характеризует открытость: вокруг каждого x ∈ s
-- существует шар положительного радиуса, целиком лежащий в s.
#check Metric.isOpen_iff
-- mem_closure_iff характеризует a ∈ closure s: для каждого ε > 0
-- есть b ∈ s с dist a b < ε. Выбранная b может зависеть от ε.
#check Metric.mem_closure_iff
-- nhds_basis_ball утверждает, что шары с центром a и радиусами ε > 0
-- образуют базис фильтра окрестностей a.
#check Metric.nhds_basis_ball
-- nhds_basis_closedBall даёт базис из замкнутых шаров с ε > 0;
-- принадлежность базису окрестностей не означает открытость самого шара.
#check Metric.nhds_basis_closedBall

-- Метрика уже задаёт топологию на X, а atTop относится к индексам ℕ.
-- Metric.tendsto_atTop переводит предел в условие: для каждого ε > 0
-- найдётся порог N, после которого все значения ближе ε к a.
-- Это готовая эквивалентность; u и a выводятся из ожидаемого типа.
example {X : Type*} [MetricSpace X] {u : ℕ → X} {a : X} :
    Tendsto u atTop (𝓝 a) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (u n) a < ε :=
  Metric.tendsto_atTop

-- continuous_fst и continuous_snd доказывают непрерывность проекций X × X → X.
-- hf.comp continuous_fst даёт непрерывность p ↦ f p.1, аналогично для p.2.
-- Метод .dist получает эти два доказательства с общей областью X × X
-- и возвращает непрерывность расстояния между их значениями в Y.
example {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) :
    Continuous (fun p : X × X => dist (f p.1) (f p.2)) :=
  (hf.comp continuous_fst).dist (hf.comp continuous_snd)

-- В цели a ∈ ball a r требуется dist a a < r. Расстояние до себя равно 0,
-- а hr уже доказывает 0 < r. Metric.mem_ball_self hr соединяет эти факты.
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

end DrillLean.C11_Topology.Lesson118
