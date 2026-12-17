import Mathlib

set_option autoImplicit false
open BigOperators Finset
open Function
open Classical

namespace DrillLean.C05_NumberTheory.Lesson075

#check' Nat.Coprime
#check' Nat.Prime.dvd_mul
#check' Nat.Prime.dvd_of_dvd_pow
#check' Nat.Prime.eq_one_or_self_of_dvd
#check' Nat.Prime.two_le
#check' Nat.prime_def_lt
#check' Nat.prime_def_lt.mp
#check' Nat.prime_three
#check' Nat.prime_two
#check' Nat.prime_two.dvd_mul
#check' Nat.prime_two.dvd_of_dvd_pow
#check' Nat.add_one_ne_add_one_iff
#check' Nat.dvd_gcd
#check' Nat.dvd_mod_iff
#check' Nat.dvd_one
#check' Nat.gcd
#check' Nat.gcd.induction
#check' Nat.gcd_zero_right
#check' Nat.mod_zero
#check' Nat.one_ne_zero


-- mil
theorem even_of_even_sqr
  {m : ℕ} (h : 2 ∣ m ^ 2) : 2 ∣ m := by
  rw [pow_two] at h
  rw [Nat.prime_two.dvd_mul] at h
  obtain ⟨h_l, h_r⟩ := h
  apply Exists.intro h_l
  exact h_r
  rename_i h
  exact h

example {m n : ℕ} (coprime_mn : m.Coprime n) : m ^ 2 ≠ 2 * n ^ 2 := by
  intro sqr_eq
  have h2dmm : 2 ∣ m ^ 2 := by
    apply Exists.intro (n * n)
    nlinarith
  have : 2 ∣ m := even_of_even_sqr h2dmm
  obtain ⟨k, meq⟩ := dvd_iff_exists_eq_mul_left.mp this
  have : 2 * (2 * k ^ 2) = 2 * n ^ 2 := by
    rw [← sqr_eq, meq]
    ring
  have : 2 * k ^ 2 = n ^ 2 := by
    simp at this
    apply this

  have : 2 ∣ n := by
    have h2dnn : 2 ∣ n ^ 2 := by
      apply Exists.intro (k ^ 2)
      exact this.symm
    have := Nat.prime_two.dvd_of_dvd_pow h2dnn
    exact this

  have : 2 ∣ m.gcd n := by
    rename_i h0 h1 h2
    exact @Nat.dvd_gcd 2 m n h0 this
    -- unfold Nat.gcd
    -- split
    -- exact this
    -- rename_i h0 h1 h2
    -- rename_i h
    -- clear * - h this
    -- induction m, n using Nat.gcd.induction with
    -- | H0 n =>
    --   simp only [Nat.mod_zero]
    --   simp only [Nat.gcd_zero_right]
    --   exact this
    -- | H1 m n hpos h' =>
    --   have h''' := @Nat.dvd_gcd 2 n m this h
    --   simp_all
    --   have hiv := @Nat.dvd_gcd 2 m n h this
    --   have hv := (@Nat.dvd_mod_iff 2 n m h).mpr this
    --   specialize h' hv
    --   have hvi := @Nat.dvd_gcd 2 (n % m) m hv h
    --   exact hvi
  unfold Nat.Coprime at coprime_mn
  rw [coprime_mn] at this
  absurd this
  rw [Nat.dvd_one]
  change 2 ≠ 1
  rw [Nat.add_one_ne_add_one_iff]
  exact Nat.one_ne_zero
--/mil

example
  {p a b : ℕ}
  (hp : p.Prime)
  (h : p ∣ a*b) :
  p ∣ a ∨ p ∣ b := hp.dvd_mul.mp h
example
  {a b : ℕ}
  (h : 3*a = 3*b) :
  a=b := by omega
example
  :Nat.Coprime 12 7 := by norm_num

theorem prime_dvd_cube
  {p m : ℕ}
  (hp : p.Prime)
  (h : p ∣ m^3)
  : p ∣ m := by
  exact hp.dvd_of_dvd_pow h
-- Моё прочтение:

theorem common_prime_impossible
  {p m n : ℕ}
  (hp : p.Prime)
  (hm : p ∣ m)
  (hn : p ∣ n)
  (hc : m.Coprime n) :
  False:= by
    have h_pmgcdn := @Nat.dvd_gcd p m n hm hn
    unfold Nat.Coprime at hc
    rw [hc] at h_pmgcdn
    rw [Nat.dvd_one] at h_pmgcdn
    rw [h_pmgcdn] at hp
    have h_pne1 := Nat.prime_one_false hp
    exact h_pne1


-- Моё прочтение: если m и n взаимно просты, то их наибольший делитель равен 0. По условию m и n каждое делится на p, значит их произведение также делится на p. Т.о. m, n и m * n каждое делится на p без остатка, а т.к. наибольший общий делитель m и n равен 1, то p = 1, а в Lean 1 не является простым.

theorem two_divides_both
  {m n : ℕ} (h : m^2 = 2*n^2) :
  2 ∣ m ∧ 2 ∣ n := by
  have h_2dvdm := @Nat.prime_two.dvd_of_dvd_pow 2 m 2 ?_
  swap
  apply Exists.intro (n ^ 2)
  exact h
  simp only [h_2dvdm, true_and]
  -- have  : 2 ∣ 2 * m := by
  have := @Nat.prime_two.dvd_of_dvd_pow 2 n 2 ?_
  exact this
  obtain ⟨wm, h_wm⟩ := h_2dvdm
  apply Exists.intro (wm ^ 2)
  rw [h_wm] at h
  ring_nf
  linarith

theorem no_reduced_square_two
  {m n : ℕ}
  (hc : m.Coprime n)
:
  m ^ 2 ≠ 2 * n ^ 2
:= by
  by_contra! hcntr
  obtain ⟨h_l, h_r⟩ := two_divides_both hcntr
  exact common_prime_impossible Nat.prime_two h_l h_r hc

end DrillLean.C05_NumberTheory.Lesson075
