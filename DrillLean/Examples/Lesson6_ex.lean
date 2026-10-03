import Mathlib

-- Цель ∃: witness выбираешь ты.
example (N : ℕ) (hN : N ≥ 10) :
    ∃ n : ℕ, n ≥ 10 := by
  apply Exists.intro N
  exact hN

-- То же самое одним выражением:
example (N : ℕ) (hN : N ≥ 10) :
    ∃ n : ℕ, n ≥ 10 := by
  exact Exists.intro N hN

-- Гипотеза ∃: witness уже находится внутри h.
example (h : ∃ n : ℕ, n ≥ 10) :
    ∃ n : ℕ, n ≥ 10 := by
  cases h with
  | intro n hn =>
    exact Exists.intro n hn

-- После cases witness входит в scope только внутри ветки.
example
    (P : ℕ → Prop)
    (h : ∃ n : ℕ, P n) :
    ∃ n : ℕ, P n := by
  cases h with
  | intro n hn =>
    -- здесь доступны n и hn
    exact Exists.intro n hn

-- Напоминание про скрытую импликацию:
--
-- ∀ n ≥ N, P n
-- это
-- ∀ n, n ≥ N → P n
example
    (P : ℕ → Prop)
    (N : ℕ)
    (h : ∀ n ≥ N, P n) :
    P N := by
  exact h N (le_refl N)

-- Старые знакомые формы:
--
-- intro x
-- intro hx
-- constructor
-- exact hx
-- apply h
--
-- cases h with
-- | intro x hx => ...
--
-- match h with
-- | ...
--
-- apply Exists.intro x
-- exact Exists.intro x hx
--
-- h.1
-- h.2
-- Or.left hx
-- Or.right hx
--
-- rw [h]
-- rw [← h]
-- h.symm
--
-- unfold Name
