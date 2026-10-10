import Mathlib
import DrillLean.Lesson18

open Filter
open PositiveLimitPractice
open scoped Topology Real Metric

namespace LimitOrderPractice

theorem eventually_strict_order
  (u : ℕ → ℝ)
  (a : ℝ)
  (hu: Tendsto u atTop (𝓝 a))
  (v : ℕ → ℝ)
  (b: ℝ)
  (hv: Tendsto v atTop (𝓝 b))
  (hab: a < b) :
  ∃ N, ∀ n ≥ N, u n < v n := by
  simp only [Metric.tendsto_atTop, Real.dist_eq] at *
  set ε := (b - a) / 4
  have hε : ε > 0 := by
    aesop
  specialize hu ε hε
  specialize hv ε hε
  simp only [ε] at hv hu
  obtain ⟨Nv, hv⟩ := hv
  obtain ⟨Nu, hu⟩ := hu
  apply Exists.intro (Nu + Nv)
  intro n hn
  have hnu : n ≥ Nu := by
    linarith
  have hnv : n ≥ Nv := by
    linarith
  specialize hv n hnv
  specialize hu n hnu
  rw [abs_lt] at hu hv
  rcases hu with ⟨_, right_u⟩
  rcases hv with ⟨_, right_v⟩
  linarith

theorem limit_le_of_eventually_le
  (u : ℕ → ℝ)
  (a : ℝ)
  (hu: Tendsto u atTop (𝓝 a))
  (v : ℕ → ℝ)
  (b: ℝ)
  (hv: Tendsto v atTop (𝓝 b))
  (huv: ∃ N, ∀ n ≥ N, u n ≤ v n):
  a ≤ b := by
  by_contra! h
  have hcn := eventually_strict_order v b hv u a hu h
  rcases hcn with ⟨N', h'⟩
  rcases huv with ⟨N'', h''⟩
  set n := N' + N''
  specialize h' n ?_
  simp_all only [n]
  linarith
  specialize h'' n ?_
  simp_all only [n]
  linarith
  linarith

end LimitOrderPractice
