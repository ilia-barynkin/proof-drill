import Mathlib

open Filter
open scoped Topology Metric

set_option autoImplicit false

namespace SqueezePractice

/- 1. squeeze_limit

Пусть u, v, w : ℕ → ℝ и L : ℝ.
Известно:
  u n → L;
  w n → L;
  начиная с некоторого N: u n ≤ v n ≤ w n.

Докажи: v n → L.

Через определение предела ε–N,
без готовой теоремы о зажатой последовательности.
-/

-- последовательность, значения которой не выходит за пределы двух других последовательностей, стремящихся к L, стремится к L

theorem squeeze_limit
  (u v w : ℕ → ℝ)
  (L : ℝ)
  (hu: Tendsto u atTop (𝓝 L))
  (hw: Tendsto w atTop (𝓝 L))
  (huw: ∃ N : ℕ, ∀ n ≥ N, u n ≤ v n ∧ v n ≤ w n):
  Tendsto v atTop (𝓝 L) := by
  simp_all [Metric.tendsto_atTop, dist]
  intro ε hε
  specialize hu ε hε
  specialize hw ε hε
  rcases hu with ⟨N_u, hu⟩
  rcases hw with ⟨N_w, hw⟩
  rcases huw with ⟨N_uw, huw⟩
  set Nm := max N_uw (max N_u N_w)
  apply Exists.intro Nm
  intro n hn
  specialize hu n ?_
  have : N_u ≤ Nm := by aesop
  linarith
  specialize hw n ?_
  have : N_w ≤ Nm := by aesop
  linarith
  specialize huw n ?_
  have : N_uw ≤ Nm := by aesop
  linarith
  simp_all [abs]
  rcases hw with ⟨lw, rw⟩
  rcases hu with ⟨lu, ru⟩
  rcases huw with ⟨luw, ruw⟩
  constructor
  linarith
  linarith

/- 2. tendsto_of_abs_error_bound

Пусть u, r : ℕ → ℝ и L : ℝ.
Известно:
  r n → 0;
  начиная с некоторого N: |u n - L| ≤ r n.

Докажи: u n → L.
-/

-- если при приближении последовательности к L она ограничена сверху rn + L и снизу L - rn, а последовательность rn стремится к нулю, то она стремится к L

theorem tendsto_of_abs_error_bound
  (u r : ℕ → ℝ)
  (L : ℝ)
  (hrn : Tendsto r atTop (𝓝 0))
  (hur : ∃ N : ℕ, ∀ n ≥ N, |u n - L| ≤ r n):
  Tendsto u atTop (𝓝 L) := by
  have hraln := hrn.add_const L
  set raln := fun n:ℕ => r n + L
  have hnrsln := hrn.neg.add_const L
  set nrsln := fun n:ℕ => -r n + L
  simp only [zero_add, neg_zero] at hraln hnrsln
  refine squeeze_limit nrsln u raln L ?_ hraln ?_
  exact hnrsln
  simp only [abs_le] at hur
  simp_all only [raln, nrsln, ge_iff_le, neg_le_sub_iff_le_add, tsub_le_iff_right, neg_add_le_iff_le_add]
  conv at hur =>
    pattern u _ + r _
    rw [add_comm]
  exact hur

/- 3. bounded_mul_vanishing

Пусть a, b : ℕ → ℝ и M : ℝ, M ≥ 0.
Известно:
  a n → 0;
  начиная с некоторого N: |b n| ≤ M.

Докажи: a n * b n → 0.
Сходимость b не предполагается.
-/

-- tendsto_zero_of_sq_tendsto_zero
-- Пусть (u : ℕ → ℝ). Известно, что (uₙ)² → 0.
-- Докажи, что uₙ→0, через определение предела ε–N.
-- Сигнатура и доказательство — за тобой.

theorem tendsto_zero_of_sq_tendsto_zero
  (u: ℕ → ℝ)
  (hu: Tendsto (u ^ 2) atTop (𝓝 0)):
  Tendsto u atTop (𝓝 0):= by
  simp_all only [Metric.tendsto_atTop, dist]
  intro ε hε
  specialize hu (ε ^ 2) ?_
  nlinarith
  rcases hu with ⟨N, hu⟩
  apply Exists.intro N
  intro n hn
  specialize hu n hn
  --aesop?
  simp_all only [Pi.pow_apply, sub_zero, abs_pow, sq_abs, ge_iff_le]
  refine abs_lt_of_sq_lt_sq hu ?_
  linarith

-- произведение стремящейся к 0 последовательности a и любой ограниченной с двух сторон значением M последовательности b, стремится к нулю
-- эта хуйня меня выебала в рот и в жопу
-- у Lean тупо нет нормального средства для неравенств, вместо этого набор нечитаемых и незапоминаемых лемм и linarith которое не работает в половине случаев
-- ладно бы еще оно как-то примерно логически следовало из tendsto_of_abs_error_bound, но сама эта теорема связана с этой херней супер-косвенно
-- если бы гугл не подсказал про gcongr так и сидел бы
-- признаю свою тупизну, можешь шеймить

theorem bounded_mul_vanishing
  (a b : ℕ → ℝ)
  (M : ℝ)
  (hM : M ≥ 0)
  (ha : Tendsto a atTop (𝓝 0))
  (hb : ∃ N : ℕ, ∀ n ≥ N, |b n| ≤ M):
  Tendsto (a * b) atTop (𝓝 0) := by
  --let r := |a|
  have haa := (ha.abs).mul_const M
  set r: ℕ → ℝ := fun n => |a n| * M
  aesop
  refine tendsto_of_abs_error_bound (a * b) r 0 haa ?_
  simp_all only [Metric.tendsto_atTop, dist, sub_zero]
  aesop
  apply Exists.intro w
  intro n hn
  specialize h n hn
  gcongr
end SqueezePractice
