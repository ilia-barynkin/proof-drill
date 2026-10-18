import Mathlib
import DrillLean.Lesson22

open Filter SqueezePractice Real
open scoped Topology

set_option autoImplicit false

namespace QuotientLimitPractice


/- ============================================================
   1. abs_lower_bound

Пусть b : ℝ, b ≠ 0 и

    |x - b| < |b| / 2.

Докажи:

    |b| / 2 < |x|.

То есть число, достаточно близкое к ненулевому b,
не может иметь сколь угодно маленький модуль.
-/
theorem abs_lower_bound
  (b x: ℝ)
  (hb: b ≠ 0) -- здесь это вообще не нужно
  (hxb: |x - b| < |b| / 2) :
  |b| / 2 < |x| := by
  --have hbp : |b| > 0 := by aesop
  have h : |x - b| = |b - x| := by
    exact abs_sub_comm x b
  rw [h] at hxb
  have h' : |b| - |x| ≤ |b-x| := by
    exact abs_sub_abs_le_abs_sub b x

  replace hxb : |b| - |x| < |b| /2 := by linarith
  linarith

/- ============================================================
   2. denominator_away_from_zero

Пусть последовательность v : ℕ → ℝ сходится к b,
причём b ≠ 0.

Докажи, что существует N : ℕ, такое что
для всех n ≥ N выполняется:

    |b| / 2 < |v n|.

Используй первую теорему.
-/

theorem denominator_away_from_zero
  (v: ℕ -> ℝ)
  (b : ℝ)
  (hb: b ≠ 0)
  (hv: Tendsto v atTop (𝓝 b)):
  ∃ N: ℕ, ∀ n ≥ N, |b| / 2 < |v n| := by
  simp only [Metric.tendsto_atTop, dist] at hv
  have : |b| /2 > 0 := by
    positivity
  specialize hv (|b| / 2) this
  clear this
  rcases hv with ⟨N, h⟩
  apply Exists.intro N
  intro n hn
  specialize h n hn
  apply abs_lower_bound b (v n) hb at h
  exact h




/- ============================================================
   3. eventually_bounded_inverse

Пусть

    v n → b,
    b ≠ 0.

Докажи, что существуют C > 0 и N : ℕ,
такие что для всех n ≥ N:

    |(v n)⁻¹| ≤ C.

Здесь C — вещественная константа,
не зависящая от n.

В отличие от предыдущего задания,
нужно получить уже верхнюю границу
для обратных величин.
-/
theorem eventually_bounded_inverse
  (v: ℕ -> ℝ)
  (b : ℝ)
  (hv : Tendsto v atTop (𝓝 b))
  (hb: b ≠ 0):
  ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, |(v n)⁻¹| ≤ C := by
  have h:= denominator_away_from_zero v b hb hv
  rcases h with ⟨N, h⟩
  apply Exists.intro (|b| / 2)⁻¹
  constructor
  · positivity
  apply Exists.intro N
  intro n hn
  specialize h n hn
  have _1 : |b| / 2 > 0 := by
    positivity
  have _2 : |v n| > 0 := by
    linarith
  have := (inv_lt_inv₀ _2 _1).mpr h
  simp_all
  exact this.le

/- ============================================================
   4. vanishing_quotient

Пусть две последовательности u, v : ℕ → ℝ
удовлетворяют условиям:

    u n → 0,
    v n → b,
    b ≠ 0.

Докажи:

    u n / v n → 0.

Математический смысл:
если числитель стремится к нулю,
а знаменатель отделён от нуля,
частное тоже стремится к нулю.

Можешь переиспользовать №3 и свою
bounded_mul_vanishing из Lesson22.
Метод доказательства выбираешь сам.
-/

#check bounded_mul_vanishing

theorem vanishing_quotient
  (u v : ℕ → ℝ)
  (b : ℝ)
  (hb: b ≠ 0)
  (hu: Tendsto u atTop (𝓝 0))
  (hv: Tendsto v atTop (𝓝 b)):
  Tendsto (u / v) atTop (𝓝 0) := by
  have h' := eventually_bounded_inverse v b hv hb
  rcases h' with ⟨C, hC, h'⟩
  apply bounded_mul_vanishing u (v⁻¹) C hC.le hu h'

end QuotientLimitPractice
