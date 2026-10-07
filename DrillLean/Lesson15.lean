import Mathlib

open Filter
open Topology Real Metric

set_option autoImplicit false

namespace ContinuousPractice

-- Докажи, что для любых a c : ℝ функция
-- x ↦ x + c
-- непрерывна в точке a.
-- Здесь именно раскрой ContinuousAt через Metric.continuousAt_iff.

theorem continous_at_point_add_const:
  ∀ c a: ℝ, ContinuousAt (fun x: ℝ => x + c) a := by
    intros c a
    simp only [continuousAt_iff, dist_eq]
    intros ε hε
    simp_all
    constructor
    · constructor
      · exact hε
      · intros x hx
        exact hx


-- Докажи, что для любых a k : ℝ функция
-- x ↦ k * x
-- непрерывна в точке a.
-- Постарайся обойтись без разбора случая k = 0. Удобный выбор:
-- δ = ε / (|k| + 1).
theorem continuous_mul_const:
  ∀ k a : ℝ, ContinuousAt (fun x: ℝ => k * x) a := by
  intros k a
  simp only [continuousAt_iff, dist_eq]
  intros ε hε
  let δ : ℝ := ε / (|k| + 1)
  have hδ : δ > 0 := by
    unfold δ
    positivity
  apply Exists.intro δ
  constructor
  · exact hδ
  · intros x hx
    rw [←mul_sub]
    rw [abs_mul]
    have hxa_nonneg: |x - a| ≥ 0 := by
      positivity
    unfold δ at hx
    rw [lt_div_iff₀] at hx
    nlinarith [hxa_nonneg]
    positivity

-- Пусть f g : ℝ → ℝ непрерывны в точке a. Докажи из ε–δ-определения, что
-- x ↦ f x + g x
-- тоже непрерывна в a.
-- Здесь не используй готовую библиотечную лемму о непрерывности суммы. Смысл задачи — самому собрать доказательство: ε / 2 и минимум двух δ.
  theorem continuous_sum
    (a: ℝ)
    (f g : ℝ -> ℝ)
    (hf: ContinuousAt (fun x => f x) a)
    (hg: ContinuousAt (fun x => g x) a):
    ContinuousAt (fun x => f x + g x) a := by
    simp only [continuousAt_iff, dist_eq] at *
    intros ε hε
    let εfg := ε / 2
    have hεfg : εfg > 0 := by
      simp_all only [gt_iff_lt, div_pos_iff_of_pos_left, Nat.ofNat_pos, εfg]
    specialize hf εfg hεfg
    specialize hg εfg hεfg
    unfold εfg at *
    rcases hg with ⟨δ₁, hδ₁, hg⟩
    rcases hf with ⟨δ₂, hδ₂, hf⟩
    let δ := min δ₁ δ₂
    have hδ : δ > 0 := by
      -- aesop?
      simp_all only [lt_min_iff, and_self, δ]
    apply Exists.intro δ
    constructor
    · exact hδ
    · intro x hx
      unfold δ at hx
      have hx₁ : |x - a| < δ₁ := by
        -- aesop?
        simp_all only [gt_iff_lt, div_pos_iff_of_pos_left, Nat.ofNat_pos, lt_min_iff, and_self, δ]
      specialize hg hx₁
      have hx₂ : |x - a| < δ₂ := by
        -- aesop?
        simp_all only [gt_iff_lt, div_pos_iff_of_pos_left, Nat.ofNat_pos, lt_min_iff, and_self, δ]
      specialize hf hx₂
      have hfg : |f x - f a| + |g x - g a| < ε := by
        nlinarith
      have : |f x - f a| + |g x - g a| ≥ |f x - f a + (g x - g a)| := by
        exact abs_add_le (f x - f a) (g x - g a)
      ring_nf at this
      ring_nf
      simp_all
      calc
        |f x + g x - f a - g a| = |f x - f a + g x - g a| := by ring_nf
        _ ≤ |f x - f a| + |g x - g a| := by
          exact this
        _ < ε := by
          exact hfg

-- Пусть f : ℝ → ℝ непрерывна в a, а последовательность u : ℕ → ℝ стремится к a. Докажи, что
-- f ∘ u
-- стремится к f a.
-- Здесь, наоборот, ε–δ раскрывать не надо. Попробуй связать ContinuousAt с уже знакомым тебе Tendsto.

theorem composition_bound
  (u: ℕ → ℝ)
  (f: ℝ → ℝ)
  (a: ℝ)
  (hf: ContinuousAt (fun x => f x) a)
  (hu: Tendsto u atTop (𝓝 a)):
  Tendsto (f ∘ u) atTop (𝓝 (f a)) := by
  simp only [continuousAt_iff, dist_eq] at hf
  simp only [Metric.tendsto_atTop, Real.dist_eq] at *
  intros ε hε
  specialize hf ε hε
  rcases hf with ⟨δ, hδ⟩
  specialize hu δ
  rcases hδ with ⟨h⟩
  specialize hu h
  rcases hu with ⟨N, hN⟩
  apply Exists.intro N
  intro n hn
  specialize hN n hn
  --aesop?
  simp_all only [gt_iff_lt, ge_iff_le, Function.comp_apply]

end ContinuousPractice
