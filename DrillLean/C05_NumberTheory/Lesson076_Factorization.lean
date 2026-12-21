import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.C05_NumberTheory.Lesson076

#check' Nat.factorization
#check' Nat.factorization_mul
#check' Nat.factorization_pow
#check' Nat.Prime.factorization
#check' Nat.primeFactorsList
#check' Nat.prod_primeFactorsList
#check' Nat.prime_of_mem_primeFactorsList

theorem factorization_mul' {m n : ℕ} (mnez : m ≠ 0) (nnez : n ≠ 0) (p : ℕ) :
    (m * n).factorization p = m.factorization p + n.factorization p := by
  rw [Nat.factorization_mul mnez nnez]
  rfl

theorem factorization_pow' (n k p : ℕ) :
    (n ^ k).factorization p = k * n.factorization p := by
  rw [Nat.factorization_pow]
  rfl

theorem Nat.Prime.factorization' {p : ℕ} (prime_p : p.Prime) :
    p.factorization p = 1 := by
  rw [prime_p.factorization]
  simp

theorem valuation_product
  {a b : ℕ}
  (ha : a ≠ 0)
  (hb : b ≠ 0)
  (p : ℕ)
:
  (a*b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul]
  rw [Finsupp.coe_add]
  rw [Pi.add_apply]
  apply ha
  apply hb

theorem prime_times_square
  {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0):
  (p*n^2).factorization p = 1+2*n.factorization p := by
  rw [Nat.factorization_mul]
  simp [@Nat.Prime.factorization' p hp]
  exact Nat.Prime.ne_zero hp
  intro h
  rw [Nat.pow_eq_zero] at h
  obtain ⟨h⟩  := h
  contradiction

theorem no_prime_square_ratio
  {p m n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
  m^2 ≠ p*n^2 := by
  by_contra! hc
  apply congrArg (fun x => x.factorization p) at hc
  rw [@prime_times_square p n hp hn] at hc
  rw [factorization_pow'] at hc
  set l : ℕ := 2 * m.factorization p with hl
  set r : ℕ := 1 + 2 * n.factorization p with hr
  have hl_even : Even l := by
    rw [Nat.even_iff]
    rw [hl]
    omega
  have hr_odd : Odd r := by
    rw [Nat.odd_iff]
    rw [hr]
    omega
  have h_even_not_odd := Nat.not_odd_iff_even.mpr hl_even
  rw [hc] at h_even_not_odd
  contradiction

theorem root_exponent_obstruction
  {m n r k p : ℕ} (hn : n ≠ 0) (h : m^k = r*n^k)
:
  --k=0 и r=0 входят в утверждение. - ?
  k ∣ r.factorization p
:= by
  rcases r with _ | r1
  simp
  apply congrArg (fun x => x.factorization p) at h
  rw [factorization_mul', factorization_pow', factorization_pow'] at h
  apply Exists.intro (m.factorization p - n.factorization p)
  swap
  by_contra! hc
  have t: r1 < 0 := by
    linarith
  have nt := Nat.zero_le r1
  contradiction
  swap
  by_contra! hc
  rw [Nat.pow_eq_zero] at hc
  obtain ⟨hcl, _⟩ := hc
  contradiction
  replace h : (r1 + 1).factorization p  = k * m.factorization p -  k * n.factorization p := by
    omega
  rw [Nat.mul_sub]
  exact h

end DrillLean.C05_NumberTheory.Lesson076
