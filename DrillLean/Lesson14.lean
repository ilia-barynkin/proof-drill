import Mathlib

open Filter
open scoped Topology

set_option autoImplicit false

namespace PositiveLimitPractice


/- ============================================================
   1. point_pos_from_near

Пусть L > 0 и

    |x - L| < L / 2.

Сформулируй и докажи теорему, что

    0 < x.

Здесь вся математика — извлечь из модуля нижнюю оценку на x.
-/

-- theorem point_pos_from_near ...

theorem point_pos_from_near
    (x: ℝ)
    (L: ℝ)
    (hL: L > 0)
    (h: |x - L| < L / 2):
    0 < x := by
    rw [abs_lt] at h
    linarith


/- ============================================================
   2. tail_near_half

Пусть

    u n → L

и L > 0.

Сформулируй теорему:

    начиная с некоторого N,

        |u n - L| < L / 2.

Это прямое применение определения предела
с ε = L / 2.
-/

theorem tail_near_half
    (u: ℕ → ℝ)
    (L: ℝ)
    (h: Tendsto u atTop (𝓝 L))
    (hL: L > 0):
    ∃ N, ∀ n ≥ N, |u n - L| < L / 2 := by
    simp only [Metric.tendsto_atTop, Real.dist_eq] at h
    have : L / 2 > 0 := by
        linarith
    specialize h (L / 2) this
    exact h

/- ============================================================
   3. eventually_positive

Пусть

    u n → L

и L > 0.

Сформулируй и докажи:

    начиная с некоторого N,

        0 < u n.

Используй две предыдущие теоремы.
-/

theorem eventually_positive
    (u: ℕ → ℝ)
    (L: ℝ)
    (hL: L > 0)
    (h: Tendsto u atTop (𝓝 L)):
    ∃ N: ℕ, ∀ n ≥ N, 0 < u n := by
    have htnh := tail_near_half u L h hL
    rcases htnh with ⟨N, h⟩
    apply Exists.intro N
    intros n hn
    have hppfn := point_pos_from_near (u n) L hL (h n hn)
    exact hppfn

/- ============================================================
   4. eventually_above_half_limit

Докажи немного более сильный результат:

если

    u n → L
    L > 0,

то начиная с некоторого N

    L / 2 < u n.

Здесь уже сам реши, какие из предыдущих результатов
удобно переиспользовать, а какие нет.
-/

theorem eventually_above_half_limit
    (u: ℕ -> ℝ)
    (L: ℝ)
    (hL: L > 0)
    (h: Tendsto u atTop (𝓝 L)):
    ∃ N: ℕ, ∀ n ≥ N, L / 2 < u n := by
    have htnh := tail_near_half u L h hL
    rcases htnh with ⟨N, hN⟩
    apply Exists.intro N
    intros n hn
    specialize hN n hn
    rw [abs_lt] at hN
    linarith



end PositiveLimitPractice
