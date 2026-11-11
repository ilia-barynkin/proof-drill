import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.NumberTheory.Lesson74

/-!
Урок 74. Рекурсивный факториал и конечные суммы

Цель: согласовать рекурсивное определение, индукцию и суммы по range.
Предпосылки: №72; индукция по ℕ, ring, omega.
range n содержит 0,…,n−1. open BigOperators включает ∑ и ∏.
В ℕ деление округляет вниз; сначала удобно доказать равенство без деления.
fac ниже — учебная функция, отличная по имени от Nat.factorial.

Источник: Mathematics in Lean, разделы 5.2.
Разбор и рисунки: README.md; точные леммы: Cheatsheet.md.
Прочитай примеры, затем сам напиши сигнатуры theorem и доказательства.
-/

#check Finset.sum_range_succ
#check Finset.prod_range_succ
#check Nat.div_eq_of_eq_mul_right
#check Nat.dvd_factorial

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

/- 1. factorial_agrees
Дано:
  (n : ℕ)
Докажи:
  fac n = Nat.factorial n

-/
-- Моё прочтение:
-- Здесь напиши theorem factorial_agrees с собственными параметрами и доказательством.

/- 2. factorial_lower_bound
Дано:
  (n : ℕ)
Докажи:
  2^(n-1) ≤ fac n
Повторение: усечённое вычитание в ℕ.
-/
-- Моё прочтение:
-- Здесь напиши theorem factorial_lower_bound с собственными параметрами и доказательством.

/- 3. sum_naturals
Дано:
  (n : ℕ)
Докажи:
  2*(∑ i ∈ Finset.range (n+1), i) = n*(n+1)
Докажи индукцией; затем можешь оформить вариант с /2.
-/
-- Моё прочтение:
-- Здесь напиши theorem sum_naturals с собственными параметрами и доказательством.

/- 4. sum_squares
Дано:
  (n : ℕ)
Докажи:
  6*(∑ i ∈ Finset.range (n+1), i^2) = n*(n+1)*(2*n+1)
Синтез: индукция и полиномиальное тождество.
-/
-- Моё прочтение:
-- Здесь напиши theorem sum_squares с собственными параметрами и доказательством.

/- Проверка по памяти: Назови новые слагаемое и множитель для range (n+1). Почему нельзя без условий сокращать /2? -/

end DrillLean.NumberTheory.Lesson74
