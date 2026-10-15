import Mathlib

open Filter
open Topology Real Metric

set_option autoImplicit false

namespace ContinuousSignPractice

/- ============================================================
   1. positive_near

Пусть f : ℝ → ℝ непрерывна в точке a
и f(a) > 0.

Докажи, что существует δ > 0, такое что
для любого x:

    |x - a| < δ  →  f(x) > 0.

Это локальная положительность непрерывной функции.
-/

theorem positive_near
  (f: ℝ → ℝ)
  (a : ℝ)
  (hf : ContinuousAt f a)
  (hfa: f a > 0) :
  ∃ δ > 0, ∀ x, |x - a| < δ → f x > 0 := by
  simp only [continuousAt_iff, dist] at hf
  specialize hf (f a) ?_
  positivity
  rcases hf with ⟨δ, hδ, hf⟩
  apply Exists.intro δ
  constructor
  exact hδ
  intro x hx
  specialize hf hx
  simp_all only [abs_lt]
  obtain ⟨left, right⟩ := hf
  linarith

/- ============================================================
   2. strict_order_near

Пусть f, g : ℝ → ℝ непрерывны в точке a.

Известно:

    f(a) < g(a).

Докажи, что существует δ > 0, такое что
для любого x:

    |x - a| < δ  →  f(x) < g(x).

Можешь переиспользовать первую теорему.
-/

theorem strict_order_near
  (f g : ℝ → ℝ)
  (a : ℝ)
  (hf : ContinuousAt f a)
  (hg : ContinuousAt g a)
  (hfg : f a < g a ):
  ∃ δ > 0, ∀ x: ℝ, |x - a| < δ → f x < g x := by
  have hgf := hg.sub hf
  have : (g - f) a > 0 := by
    simp
    exact hfg
  have hfap := positive_near (g - f) a hgf this
  conv at hfap =>
    pattern (g - f) _ > 0
    rw [Pi.sub_apply]
    rw [gt_iff_lt]
    rw [lt_sub_iff_add_lt]
    simp only [zero_add]
  exact hfap

/- ============================================================
   3. nonzero_near

Пусть f непрерывна в точке a и

    f(a) ≠ 0.

Докажи, что существует δ > 0, такое что
для любого x:

    |x - a| < δ  →  f(x) ≠ 0.

Обрати внимание: предпосылка не говорит,
положительно или отрицательно f(a).
-/

theorem nonzero_near
  (f : ℝ → ℝ)
  (a : ℝ)
  (hf : ContinuousAt f a)
  (hfa : f a ≠ 0) :
  ∃ δ > 0, ∀ x, |x - a| < δ → f x ≠ 0 := by
  have hff := hf.abs
  have : |f a| > 0 := by
    positivity
  have h := positive_near (fun x => |f x|) a hff this
  conv at h =>
    pattern |f _| > 0
    rw [gt_iff_lt]
    rw [lt_abs]
    simp only [Left.neg_pos_iff, lt_or_lt_iff_ne, ne_comm]
  exact h

/- ============================================================
   4. eventually_nonzero

Пусть:

    u : ℕ → ℝ
    u(n) → a

    f : ℝ → ℝ
    f непрерывна в a
    f(a) ≠ 0.

Докажи, что начиная с некоторого N:

    f(u(n)) ≠ 0.

Используй результат №3 и определение предела
последовательности.
-/

theorem eventually_nonzero
  (u : ℕ → ℝ)
  (a : ℝ)
  (hu : Tendsto u atTop (𝓝 a))
  (f : ℝ -> ℝ)
  (hf: ContinuousAt f a)
  (hfa: f a ≠ 0) :
  ∃ N :ℕ, ∀ n ≥ N, f (u n) ≠ 0 := by
  have h := (nonzero_near f a hf hfa)
  rcases h with ⟨δ, hδ, h⟩
  simp_all only [Metric.tendsto_atTop, dist]
  specialize hu δ hδ
  obtain ⟨N, hu⟩ := hu
  apply Exists.intro N
  intro n hn
  specialize hu n hn
  specialize h (u n)
  specialize h hu
  exact h

end ContinuousSignPractice
