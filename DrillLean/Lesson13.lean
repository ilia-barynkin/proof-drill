import Mathlib

open Filter
open scoped Topology

set_option autoImplicit false

namespace TailBoundsPractice

/- 1. Фиксированная окрестность предела.

Из u n → L получи номер N, после которого |u n - L| < 1.

Переход к привычному определению:
  simp only [Metric.tendsto_atTop, Real.dist_eq] at h

После этого h — ε–N условие через модуль. Возьми ε = 1.
-/

theorem tail_near_one
    (u : ℕ → ℝ)
    (L : ℝ)
    (h : Tendsto u atTop (𝓝 L)) :
    ∃ N : ℕ, ∀ n ≥ N, |u n - L| < 1 := by
    simp only [Metric.tendsto_atTop, Real.dist_eq] at h
    apply h 1 Real.zero_lt_one


/- 2. Оценка одного числа.

Из |x - L| < δ получи |x| < |L| + δ.
Сразу делаем для произвольного δ, чтобы использовать дальше.

Готовая библиотечная оценка:
  abs_sub_abs_le_abs_sub x L
имеет тип:
  |x| - |L| ≤ |x - L|

Совмести её с h. Оставшуюся арифметику можно поручить linarith.
-/

theorem point_bound
    (x L δ : ℝ)
    (h : |x - L| < δ) :
    |x| < |L| + δ := by
  have hxl : |x| - |L| ≤ |x - L| := by
    exact abs_sub_abs_le_abs_sub x L
  linarith


/- 3. Ограниченность хвоста.

Из u n → L получи номер N, после которого |u n| < |L| + 1.

Соедини результаты №1 и №2:
  tail_near_one — даёт номер и оценку расстояния;
  point_bound  — превращает её в оценку самого члена.
-/

theorem tail_bound_one
    (u : ℕ → ℝ)
    (L : ℝ)
    (h : Tendsto u atTop (𝓝 L)) :
    ∃ N : ℕ, ∀ n ≥ N, |u n| < |L| + 1 := by
    apply tail_near_one at h
    rcases h with ⟨N, hN⟩
    apply Exists.intro N
    intros n hn
    apply point_bound (u n) L 1
    exact hN n hn


/- 4. Произвольная ширина окрестности.

Теперь вместо единицы дано δ > 0.
Получи номер N, после которого |u n| < |L| + δ.

В ε–N условии понадобится ε = δ.
Теорема point_bound уже подходит для такого δ.
-/

theorem tail_bound
    (u : ℕ → ℝ)
    (L δ : ℝ)
    (hδ : 0 < δ)
    (h : Tendsto u atTop (𝓝 L)) :
    ∃ N : ℕ, ∀ n ≥ N, |u n| < |L| + δ := by
    simp only [Metric.tendsto_atTop, Real.dist_eq] at h
    specialize h δ hδ
    rcases h with ⟨N, hN⟩
    apply Exists.intro N
    intro n hn
    specialize hN n hn
    apply point_bound (u n) L δ hN

/- 5. Двусторонние границы хвоста.

Переведи результат tail_bound_one в две обычные оценки.

Напоминание:
  abs_lt : |t| < R ↔ -R < t ∧ t < R
-/

theorem tail_interval
    (u : ℕ → ℝ)
    (L : ℝ)
    (h : Tendsto u atTop (𝓝 L)) :
    ∃ N : ℕ, ∀ n ≥ N,
      -(|L| + 1) < u n ∧ u n < |L| + 1 := by
    apply tail_bound_one at h
    simp only [abs_lt.symm]
    exact h




end TailBoundsPractice
