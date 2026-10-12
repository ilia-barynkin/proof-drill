import Mathlib
import DrillLean.Lesson20

open Algebra
open Filter
open scoped Topology
open LimitOrderPractice

set_option autoImplicit false

namespace LimitUniquenessPractice


/- ============================================================
   1. limit_unique

Пусть одна и та же последовательность u : ℕ → ℝ
сходится одновременно к a и к b.

Докажи:

    a = b.

Используй свой результат limit_le_of_eventually_le
из Lesson20.

Нужно получить два противоположных неравенства.
-/

theorem limit_unique
    (u : ℕ → ℝ)
    (a b: ℝ)
    (hu₁ : Tendsto u atTop (𝓝 a))
    (hu₂ : Tendsto u atTop (𝓝 b)):
    a = b := by
    have hex: ∃ N, ∀ n ≥ N, u n ≤ u n := by
        apply Exists.intro 1
        intro n hn
        rfl
    have h':= LimitOrderPractice.limit_le_of_eventually_le u a hu₁ u b hu₂ hex
    have h'':= LimitOrderPractice.limit_le_of_eventually_le u b hu₂ u a hu₁ hex
    linarith


/- ============================================================
   2. eventually_equal_limits

Пусть:

    u n → a
    v n → b

и начиная с некоторого N последовательности совпадают:

    u n = v n.

Докажи:

    a = b.

Здесь уже две разные последовательности.
Повторно раскрывать ε–N не требуется.
-/

theorem eventually_equal_limits
    (u v : ℕ → ℝ)
    (a b : ℝ)
    (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b))
    (huv : ∃ N: ℕ, ∀ n ≥ N, u n = v n):
    a = b := by
    have hlev : ∃ N, ∀ n ≥ N, v n ≤ u n := by
        rcases huv with ⟨N, h⟩
        apply Exists.intro N
        intro n hn
        specialize h n hn
        linarith
    have hleu : ∃ N, ∀ n ≥ N, u n ≤ v n := by
        rcases huv with ⟨N, h⟩
        apply Exists.intro N
        intro n hn
        specialize h n hn
        linarith

    have h' := limit_le_of_eventually_le u a hu v b hv hleu
    have h'' := limit_le_of_eventually_le v b hv u a hu hlev
    linarith

/- ============================================================
   3. vanishing_difference_same_limit

Пусть:

    u n → a
    v n → b

и одновременно

    u n - v n → 0.

Докажи:

    a = b.

Это более сильный результат, чем №2:
последовательности могут никогда не совпадать,
но расстояние между их значениями стремится к нулю.

Используй первую теорему и свойства предела разности.
-/

theorem vanishing_difference_same_limit
    (u v : ℕ → ℝ)
    (a b : ℝ)
    (hu: Tendsto u atTop (𝓝 a))
    (hv: Tendsto v atTop (𝓝 b))
    (huv: Tendsto (u - v) atTop (𝓝 0)):
    a = b := by
    have hv' := huv.sub hu
    --aesop?
    simp_all only [Pi.sub_apply, sub_sub_cancel_left, zero_sub, tendsto_neg_iff]
    apply limit_unique v a b hv' hv

end LimitUniquenessPractice
