import Mathlib
import DrillLean.Lesson18
import DrillLean.Lesson17

open Filter
open scoped Topology Real Metric Nat
set_option autoImplicit false

namespace NonzeroLimitPractice

-- u : ℕ → ℝ — последовательность;
-- L : ℝ — её предел;
-- hu : Tendsto u atTop (𝓝 L);
-- hL : L ≠ 0.

-- Задача 1. Отделённость от нуля
-- Докажи, что существует номер N, начиная с которого
-- |uₙ| > |L|/2
-- Это означает, что члены последовательности со временем оказываются на некотором положительном расстоянии от нуля.

theorem ne_zero_abs_ge_zero:
  ∀ (L : ℝ), L ≠ 0 → |L| > 0 := by
    intro L hL
    exact abs_pos.mpr hL

theorem eventually_gt_of_half_abs
  (u : ℕ → ℝ)
  (L : ℝ)
  (hu : Tendsto u atTop (𝓝 L))
  (hL : L ≠ 0):
  ∃ N: ℕ, ∀ n ≥ N, |u n| > |L| / 2 := by
  have h:= hu.abs
  apply PositiveLimitPractice.eventually_above_half at h
  exact h
  apply ne_zero_abs_ge_zero L hL

-- Задача 2. Ненулевые члены
-- Используя первую теорему, докажи, что существует номер N, начиная с которого
-- uₙ ≠ 0
-- Не обращайся повторно к определению предела.

theorem eventually_ne_zero
  (u : ℕ → ℝ)
  (L : ℝ)
  (hu : Tendsto u atTop (𝓝 L))
  (hL : L ≠ 0):
  ∃ N: ℕ, ∀ n ≥ N, u n ≠ 0 := by
  have h:= hu.abs
  -- хз зачем тут теорему применять первую теорему, где есть модуль справа, если можно его сразу опустить
  apply PositiveLimitPractice.eventually_positive at h
  obtain ⟨N, h⟩ := h
  exact ⟨N, fun n hn => abs_pos.mp (h n hn)⟩
  exact ne_zero_abs_ge_zero L hL

-- Задача 3. Ограниченность обратных величин
-- Докажи, что существует номер N, начиная с которого
-- |1 / uₙ| < 2/|L|
-- Используй результат первой задачи.
-- В Lean обратную величину можно записать привычным 1 / (u n).

theorem eventually_inv_lt_double
  (L : ℝ)
  (hL : L ≠ 0)
  (u : ℕ → ℝ)
  (hu : Tendsto u atTop (𝓝 L)):
  ∃ N: ℕ, ∀ n ≥ N, |1 / u n| < 2 / |L| := by
  have h:= hu.abs
  apply PositiveLimitPractice.eventually_above_half at h
  obtain ⟨N, h⟩ := h
  apply Exists.intro N
  intro n hn
  specialize h n hn
  apply one_div_lt_one_div_of_lt at h
  simp only [one_div, inv_div, abs_inv] at *
  exact h
  simp_all
  exact ne_zero_abs_ge_zero L hL

end NonzeroLimitPractice
