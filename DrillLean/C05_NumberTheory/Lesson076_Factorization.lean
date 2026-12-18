import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.C05_NumberTheory.Lesson076

/-!
Урок 76. Показатели простых и иррациональные корни

Цель: переходить от равенств натуральных чисел к равенствам показателей
в их разложениях. Предпосылки: №75, функции, congrArg, арифметика степеней.

Для n : ℕ объект n.factorization хранит показатели простых делителей n.
-- т.е. если a = p₁^α₁ * p₂^α₂ * ... * pₙ^αₙ * ..., то a.factorization pₙ = αₙ
Его тип ℕ →₀ ℕ обозначает функцию с конечным числом ненулевых значений.
Применение n.factorization p возвращает натуральное число — показатель p.
Такое число нужно отличать от утверждения о нём, например n.factorization p = 1.
Для простого p показатель p в самом p равен единице.

Библиотечное определение для n = 0 возвращает нулевую функцию показателей.
Поэтому правило разложения произведения требует ненулевых множителей.
Это условие относится к числам a и b, а не к каждому их показателю.

Теоремы о factorization часто утверждают равенство целых функций. Чтобы читать
такое равенство в одной точке p, нужно применить обе его стороны к p.
Сложение этих функций и умножение на натуральный скаляр действуют на значения
в каждой точке. Поэтому возведение n в степень k умножает его показатели на k.


Источник: Mathematics in Lean. Разбор и рисунки: README.md; опорные леммы: Cheatsheet.md.
В заданиях самостоятельно запиши сигнатуры theorem и доказательства.
-/
-- a = p₁ ᵃ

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


theorem no_prime_square_ratio_contra:
  ∃ (p m n : ℕ), (p.Prime) ∧ (n ≠ 0) ∧ m^2 = p*n^2 := by
  apply Exists.intro 2
  apply Exists.intro 2
  apply Exists.intro 1
  constructor
  exact Nat.prime_two
  constructor
  exact one_ne_zero
  sorry




theorem no_prime_square_ratio
  {p m n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
  m^2 ≠ p*n^2 := by
  intro h
  apply congrArg p.factorization at h
  have:= Nat.Prime.factoriz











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

end DrillLean.C05_NumberTheory.Lesson076
