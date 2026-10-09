import Mathlib

open Filter
open scoped Topology Real Metric Nat
set_option autoImplicit false
namespace PositiveLimitPractice

-- Если uₙ → L и L > 0, то существует N,
-- такое что для всех n ≥ N выполняется uₙ > L/2.
theorem eventually_above_half
  (u: ℕ -> ℝ)
  (L: ℝ)
  (hL: L > 0)
  (hu: Tendsto u atTop (𝓝 L)):
  ∃ N: ℕ, ∀ n ≥ N, u n > L / 2 := by
  simp only [Metric.tendsto_atTop, Real.dist_eq, abs_lt] at hu
  have h : L / 2 > 0 := by
    --aesop
    exact half_pos hL
  specialize hu (L / 2) h
  rcases hu with ⟨N, hN⟩
  apply Exists.intro N
  intro n
  specialize hN n
  intro hn
  specialize hN hn
  rcases hN with ⟨left, right⟩
  linarith


-- 2. eventually_positive
-- Если uₙ → L и L > 0, то существует N,
-- такое что для всех n ≥ N выполняется uₙ > 0.
-- Использовать результат первой теоремы.

theorem eventually_positive
  (u: ℕ -> ℝ)
  (L: ℝ)
  (hL: L > 0)
  (hu: Tendsto u atTop (𝓝 L)):
  ∃ N: ℕ, ∀ n ≥ N, u n > 0 := by
  have h := eventually_above_half u L hL hu
  rcases h with ⟨N, hN⟩
  apply Exists.intro N
  intro n hn
  specialize hN n hn
  linarith


end PositiveLimitPractice
