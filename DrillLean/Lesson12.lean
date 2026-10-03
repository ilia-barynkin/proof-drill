import Mathlib

open Filter
open scoped Topology

#check Metric.tendsto_atTop

/- ============================================================
   1. Распаковать Tendsto
   ============================================================

Дано:

    u n → L.

Докажи привычную формулировку:

    для любого ε > 0
    существует N,
    такое что при n ≥ N

        dist (u n) L < ε.

Здесь специально используй Metric.tendsto_atTop.
Не доказывай определение фильтров вручную.
-/

example
    (u : ℕ → ℝ)
    (L : ℝ)
    (h : Tendsto u atTop (𝓝 L)) :
    ∀ ε > 0,
      ∃ N : ℕ,
        ∀ n ≥ N,
          dist (u n) L < ε := by
    rw [Metric.tendsto_atTop] at h
    exact h



/- ============================================================
   2. Та же формулировка через модуль
   ============================================================

Теперь вместо dist нужно получить

    |u n - L| < ε.

Новая штука только одна:

    Real.dist_eq

Она говорит:

    dist x y = |x - y|.
-/

example
    (u : ℕ → ℝ)
    (L : ℝ)
    (h : Tendsto u atTop (𝓝 L)) :
    ∀ ε > 0,
      ∃ N : ℕ,
        ∀ n ≥ N,
          |u n - L| < ε := by
    rw [Metric.tendsto_atTop] at h
    intros ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn_ge => Real.dist_eq (u n) L ▸ hN n hn_ge⟩


/- ============================================================
   3. Из модуля получить обычное ε-окно
   ============================================================

Дано:

    u n → L.

Докажи, что для любого ε > 0
начиная с некоторого N:

    L - ε < u n
    u n < L + ε.

Здесь пригодится:

    abs_lt.mp

Если у тебя

    h : |x| < ε

то

    abs_lt.mp h

даёт две оценки:

    -ε < x
    x < ε.
-/

example
    (u : ℕ → ℝ)
    (L : ℝ)
    (h : Tendsto u atTop (𝓝 L)) :
    ∀ ε > 0,
      ∃ N : ℕ,
        ∀ n ≥ N,
          L - ε < u n ∧
          u n < L + ε := by
  rw [Metric.tendsto_atTop] at h
  intros ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  specialize hN n hn
  rw [Real.dist_eq] at hN
  apply abs_lt.mp at hN
  rcases hN with ⟨left, right⟩
  constructor
  · linarith
  · linarith


/- ============================================================
   4. Обратное направление
   ============================================================

Теперь дано именно старое ε-окно:

    для каждого ε > 0
    начиная с некоторого N

        L - ε < u n < L + ε.

Докажи настоящий mathlib-предел:

    Tendsto u atTop (𝓝 L).

Здесь задача содержательно обратна предыдущей.

Чтобы собрать модуль обратно из двух неравенств,
есть:

    abs_lt.mpr

Но сначала тебе придётся получить неравенства
для выражения

    u n - L.
-/

example
    (u : ℕ → ℝ)
    (L : ℝ)
    (h :
      ∀ ε > 0,
        ∃ N : ℕ,
          ∀ n ≥ N,
            L - ε < u n ∧
            u n < L + ε) :
    Tendsto u atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intros ε hε
    specialize h ε hε
    rcases h with ⟨N, h⟩
    refine ⟨N, fun n hn => ?_⟩
    specialize h n hn
    rw [Real.dist_eq]
    apply abs_lt.mpr
    rw [neg_lt_sub_iff_lt_add] at *
    rw [sub_lt_iff_lt_add'] at h
    rw [sub_lt_iff_lt_add']
    exact h
