import Mathlib

set_option autoImplicit false
open BigOperators Finset
open Function
open Classical

namespace DrillLean.C05_NumberTheory.Lesson075

#check' Nat.Prime.dvd_mul
#check' Nat.Prime.dvd_of_dvd_pow
#check' Nat.dvd_gcd
#check' Nat.Coprime
#check' mul_right_inj'
#check' Nat.prime_def_lt
#check' Nat.Prime.eq_one_or_self_of_dvd
#check' Nat.prime_two
#check' Nat.prime_three
#check' pow_two


-- mil
#loogle _ % 0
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
    --rename_i h0 h1 h2
    --exact @Nat.dvd_gcd 2 m n h0 this
    unfold Nat.gcd
    split
    exact this
    rename_i h0 h1 h2
    rename_i h
    clear * - h this
    induction m, n using Nat.gcd.induction with
    | H0 n =>
      simp only [Nat.mod_zero]
      simp only [Nat.gcd_zero_right]
      exact this
    | H1 m n hpos h' =>
      have h''' := @Nat.dvd_gcd 2 n m this h
      simp_all
      have hiv := @Nat.dvd_gcd 2 m n h this
      have hv := (@Nat.dvd_mod_iff 2 n m h).mpr this
      specialize h' hv
      have hvi := @Nat.dvd_gcd 2 (n % m) m hv h
      exact hvi


  sorry

--mil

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



-- Моё прочтение:
-- Здесь напиши theorem common_prime_impossible с собственными параметрами и доказательством.

/- 3. two_divides_both
Дано:
  {m n : ℕ} (h : m^2 = 2*n^2)
Докажи:
  2 ∣ m ∧ 2 ∣ n
Синтез: исходное равенство без предположения взаимной простоты.
-/
-- Моё прочтение:
-- Здесь напиши theorem two_divides_both с собственными параметрами и доказательством.

/- 4. no_reduced_square_two
Дано:
  {m n : ℕ} (hc : m.Coprime n)
Докажи:
  m^2 ≠ 2*n^2
Можно использовать свои two_divides_both и common_prime_impossible.
-/
-- Моё прочтение:
-- Здесь напиши theorem no_reduced_square_two с собственными параметрами и доказательством.

/- Проверка по памяти: Почему утверждение о делителе степени требует простоты? Что меняется при m=n=0? -/

end DrillLean.C05_NumberTheory.Lesson075
