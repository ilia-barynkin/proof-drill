import Mathlib

open Filter


def SeqLimit
    (u : ℕ → ℝ)
    (L : ℝ) : Prop :=
  ∀ ε : ℝ,
    ε > 0 →
    ∃ N : ℕ,
      ∀ n : ℕ,
        n ≥ N →
        L - ε < u n ∧
        u n < L + ε


/- ============================================================
   1. Хвост последовательности → Eventually
   ============================================================

Дано:

  начиная с некоторого N выполняется

      u n ≤ M.

Запиши тот же факт через mathlib-овское

  ∀ᶠ n in atTop, ...

Сегодня здесь как раз используй:

  rw [eventually_atTop]
-/

example
    (u : ℕ → ℝ)
    (M : ℝ)
    (h : ∃ N : ℕ, ∀ n ≥ N, u n ≤ M) :
    ∀ᶠ n in atTop, u n ≤ M := by
      rw [eventually_atTop]
      rcases h with ⟨N, h⟩
      constructor
      · intros n h'
        exact h n h'


/- ============================================================
   2. Монотонная последовательность после N
   ============================================================

Пусть u монотонна.

Для любого фиксированного N докажи, что
начиная с некоторого момента

    u N ≤ u n.

То есть оформи обычный факт о хвосте
монотонной последовательности через atTop.
-/

example
    (u : ℕ → ℝ)
    (hu : Monotone u)
    (N : ℕ) :
    ∀ᶠ n in atTop, u N ≤ u n := by
  rw [eventually_atTop]
  unfold Monotone at hu
  constructor
  · intros n a
    exact hu a


/- ============================================================
   3. SeqLimit даёт Eventually ε-окно
   ============================================================

Пусть в нашем старом определении

    u → L.

Для ε > 0 докажи, что eventually

    L - ε < u n < L + ε.

Здесь никакой новой математики нет:
мы просто переводим наше ε–N определение
на язык фильтра atTop.
-/

example
    (u : ℕ → ℝ)
    (L ε : ℝ)
    (h : SeqLimit u L)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      L - ε < u n ∧ u n < L + ε := by
  rw [eventually_atTop]
  unfold SeqLimit at h
  specialize h ε hε
  rcases h with ⟨N, h⟩
  constructor
  · intros b ha
    specialize h b ha
    exact h

/- ============================================================
   4. Обратное направление
   ============================================================

Теперь дано:

  для каждого ε > 0 нужное ε-окно
  выполняется eventually.

Докажи наше старое SeqLimit.

То есть покажи, что две записи действительно
выражают один и тот же смысл.
-/

example
    (u : ℕ → ℝ)
    (L : ℝ)
    (h :
      ∀ ε : ℝ,
        ε > 0 →
        ∀ᶠ n in atTop,
          L - ε < u n ∧ u n < L + ε) :
    SeqLimit u L := by
  unfold SeqLimit
  intros ε hε
  specialize h ε hε
  rw [eventually_atTop] at h
  rcases h with ⟨a, h⟩
  apply Exists.intro a
  intros b hb
  exact h b hb
