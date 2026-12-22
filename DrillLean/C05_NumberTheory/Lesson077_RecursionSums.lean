import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.C05_NumberTheory.Lesson077

#check' Finset.sum_range_succ
#check' Finset.prod_range_succ
#check' Nat.div_eq_of_eq_mul_right
#check' Nat.dvd_factorial
#check' Nat.factorial.eq_2
#check' Nat.factorial_le
#check' Nat.factorial_le_pow
#check' Nat.factorial_mul_pow_le_factorial

def fac : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*fac n

example (n : ℕ) : 0 < fac n := by
  induction n with
  | zero => simp [fac]
  | succ n ih => simpa [fac] using mul_pos (Nat.succ_pos n) ih

example (n : ℕ) : fac n = ∏ i ∈ Finset.range n, (i+1) := by
  induction n with
  | zero => simp [fac]
  | succ n ih => simp [fac, ih, Finset.prod_range_succ, mul_comm]

theorem factorial_agrees
  (n : ℕ) :
  fac n = Nat.factorial n := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    have _0 : fac (n + 1)= (n + 1) * fac n  := by
      rw [ih]
      rw [fac]
      apply congrArg (fun x => (n + 1) * x) at ih
      exact ih
    rw [ih] at _0
    have _1 : (n + 1).factorial = (n + 1) * n.factorial := by
      apply Nat.factorial.eq_2 n
    rw [_0, _1]

theorem factorial_lower_bound
  (n : ℕ) :
  2^(n-1) ≤ fac n := by
  rw [factorial_agrees]
  induction n with
  | zero => simp
  | succ n ih =>
    simp_all

    cases n
    simp
    rename_i k
    simp at ih
    rw [Nat.factorial.eq_2]
    simp
    rw [pow_succ]
    ring_nf
    apply Nat.mul_le_mul_right 2 at ih

    -- блять, БУКВАЛЬНО НАХУЙ
    set a := 2 ^ k * 2
    have hko : (k + 1).factorial = (1 + k).factorial :=by
      grind
    rw [hko.symm]
    set b := (k + 1).factorial * 2
    have : 0 ≤ k * (k + 1).factorial := by
      simp_all
    nlinarith

#check' Finset.sum_range_succ

theorem sum_naturals
  (n : ℕ) :
  2*(∑ i ∈ Finset.range (n+1), i) = n*(n+1) := by
  induction n with
  |zero => simp
  |succ n ih =>
    simp [Finset.sum_range_succ] at ih
    simp [Finset.sum_range_succ]
    set a := ∑ i ∈ range n, i + n
    ring_nf
    conv =>
      pattern a * 2
      rw [Nat.mul_comm]
    rw [ih]
    ring_nf

theorem sum_squares
  (n : ℕ) :
  6 * (∑ i ∈ Finset.range (n + 1), i ^ 2) = n * ( n + 1 ) * ( 2 * n + 1) := by
  induction n with
  |zero => simp
  |succ n ih =>
    simp [Finset.sum_range_succ] at *
    set s := (∑ x ∈ range n, x ^ 2)
    set c := s + n ^ 2
    ring_nf at *
    rw [ih]
    ring_nf

end DrillLean.C05_NumberTheory.Lesson077
