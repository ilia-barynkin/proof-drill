import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.NumberTheory.Lesson73

/-!
Урок 73. Показатели простых и иррациональные корни

Цель: перевести степенное равенство в арифметику показателей простых.
Предпосылки: №72; функции ℕ→ℕ, congrArg, арифметика остатков.
n.factorization p — показатель p. Для нуля библиотека возвращает нулевую функцию;
поэтому правило произведения требует двух ненулевых множителей.
Nat.factorization_pow — равенство функций с точечным скалярным умножением.

Источник: Mathematics in Lean, разделы 5.1.
Разбор и рисунки: README.md; точные леммы: Cheatsheet.md.
Прочитай примеры, затем сам напиши сигнатуры theorem и доказательства.
-/

#check Nat.factorization_mul
#check Nat.factorization_pow
#check Nat.Prime.factorization
#check Nat.prod_primeFactorsList
#check Nat.primeFactorsList_unique

example (n k p : ℕ) : (n^k).factorization p = k*n.factorization p := by
  rw [Nat.factorization_pow]; rfl
example {p : ℕ} (hp : p.Prime) : p.factorization p = 1 := by
  rw [hp.factorization]; simp
example : (0 : ℕ).factorization 2 = 0 := by simp

/- 1. valuation_product
Дано:
  {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ)
Докажи:
  (a*b).factorization p = a.factorization p + b.factorization p

-/
-- Моё прочтение:
-- Здесь напиши theorem valuation_product с собственными параметрами и доказательством.

/- 2. prime_times_square
Дано:
  {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
Докажи:
  (p*n^2).factorization p = 1+2*n.factorization p

-/
-- Моё прочтение:
-- Здесь напиши theorem prime_times_square с собственными параметрами и доказательством.

/- 3. no_prime_square_ratio
Дано:
  {p m n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
Докажи:
  m^2 ≠ p*n^2
Здесь взаимная простота уже не нужна.
-/
-- Моё прочтение:
-- Здесь напиши theorem no_prime_square_ratio с собственными параметрами и доказательством.

/- 4. root_exponent_obstruction
Дано:
  {m n r k p : ℕ} (hn : n ≠ 0) (h : m^k = r*n^k)
Докажи:
  k ∣ r.factorization p
Обобщение: k=0 и r=0 входят в утверждение.
-/
-- Моё прочтение:
-- Здесь напиши theorem root_exponent_obstruction с собственными параметрами и доказательством.

/- Проверка по памяти: Вспомни условия factorization_mul. Почему n≠0 существенно в no_prime_square_ratio? -/

end DrillLean.NumberTheory.Lesson73
