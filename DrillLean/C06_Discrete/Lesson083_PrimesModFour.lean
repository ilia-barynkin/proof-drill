import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.C06_Discrete.Lesson083

/-!
№83. Простые числа вида $4k+3$ · Mathematics in Lean, §5.3

Цель — для любой границы найти большее простое с остатком 3 при делении на 4.
Понадобятся №79, 81 и 82. Проходи блоки I–IV по порядку.

Параметры и гипотезы записаны над целью. Знак ⊢ читается «требуется доказать».
Под каждым заданием запиши своё прочтение, затем сигнатуру и доказательство.
Свои леммы из этого файла можно использовать дальше.
-/

-- I. Остатки

-- В Lean n % d обозначает остаток от деления n на d.
#eval 27 % 4
#eval (5 * 7) % 4

/- 1. four_mul_add_three_mod
  (k : ℕ)
  ⊢ (4 * k + 3) % 4 = 3
-/


/- 2. two_le_of_mod_4_eq_3
  {n : ℕ} (h : n % 4 = 3)
  ⊢ 2 ≤ n
-/


/- 3. mod_4_eq_3_or_mod_4_eq_3
  {m n : ℕ} (h : (m * n) % 4 = 3)
  ⊢ m % 4 = 3 ∨ n % 4 = 3
-/


-- II. Простой делитель с тем же остатком

-- Для натуральных n / m означает целую часть частного.
#eval (23 / 4, 23 % 4)

/- 4. aux
  {m n : ℕ} (hd : m ∣ n) (hm : 2 ≤ m) (hlt : m < n)
  ⊢ n / m ∣ n ∧ n / m < n
-/


/- 5. smaller_factor_mod_4_eq_3
  {n : ℕ} (h : n % 4 = 3) (hn : ¬ n.Prime)
  ⊢ ∃ d : ℕ, d ∣ n ∧ d < n ∧ d % 4 = 3
-/


/- 6. exists_prime_factor_mod_4_eq_3
  {n : ℕ} (h : n % 4 = 3)
  ⊢ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3
-/


-- III. Произведение простых чисел

/- 7. prime_eq_of_dvd
  {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ q)
  ⊢ p = q
-/


/- 8. mem_of_dvd_prod_primes
  {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
  (hs : ∀ q ∈ s, q.Prime) (hd : p ∣ (∏ q ∈ s, q))
  ⊢ p ∈ s
-/


-- s.erase a удаляет a из s. Если a ∉ s, набор остаётся прежним.
#check Finset.mem_erase
-- В 4 * (∏ q ∈ s.erase 3, q) + 3 под знаком произведения стоит только q.

/- 9. factor_ne_three
  {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime)
  {p : ℕ} (hd : p ∣ (4 * (∏ q ∈ s.erase 3, q) + 3))
  ⊢ p ≠ 3
-/


-- IV. Бесконечность простых вида $4k+3$

/- 10. common_prime_eq_three
  {p k : ℕ} (hp : p.Prime) (hd : p ∣ (4 * k + 3)) (hk : p ∣ k)
  ⊢ p = 3
-/


-- №11 объединяет предыдущие блоки. Набор s может содержать любые натуральные числа.

/- 11. special_prime_outside
  (s : Finset ℕ)
  ⊢ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∉ s
-/


/- 12. primes_mod_4_eq_3_infinite
  ⊢ ∀ n : ℕ, ∃ p > n, Nat.Prime p ∧ p % 4 = 3
-/


-- По памяти. Для какого s утверждение №9 станет ложным, если заменить s.erase 3 на s?

-- Повторение по желанию. Эти задания можно оставить до следующего занятия.

/- A. three_mod_four_is_odd
  {n : ℕ} (h : n % 4 = 3)
  ⊢ n % 2 = 1
-/


/- B. smaller_special_factor
  {n : ℕ} (h : n % 4 = 3) (hn : ¬ n.Prime)
  ⊢ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p < n ∧ p % 4 = 3
-/


/- C. special_prime_after_gap
  (n gap : ℕ)
  ⊢ ∃ p : ℕ, n + gap < p ∧ p.Prime ∧ p % 4 = 3
-/


-- Ещё два упражнения из начала §5.3 для повторения №81 и №79.

/- D. union_inter_distribute
  {α : Type*} [DecidableEq α] (r s t : Finset α)
  ⊢ (r ∪ s) ∩ (r ∪ t) = r ∪ (s ∩ t)
-/


/- E. primes_infinite'
  ⊢ ∀ s : Finset ℕ, ∃ p : ℕ, p.Prime ∧ p ∉ s
-/


end DrillLean.C06_Discrete.Lesson083
