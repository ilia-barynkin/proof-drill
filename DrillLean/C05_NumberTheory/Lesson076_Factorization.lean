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
-- При ha : a ≠ 0 и hb : b ≠ 0 заключение:
-- (a*b).factorization = a.factorization + b.factorization. Обе стороны — функции.
#check' Nat.factorization_mul
-- Nat.factorization_pow n k утверждает
-- (n^k).factorization = k • n.factorization. Здесь • умножает каждый показатель на k.
#check' Nat.factorization_pow
-- Из hp : p.Prime получается равенство p.factorization функции,
-- которая равна 1 в точке p и 0 во всех остальных точках.
#check' Nat.Prime.factorization
-- Если n ≠ 0, произведение элементов списка n.primeFactorsList равно n.
-- Список содержит простые множители с повторениями.
#check' Nat.prod_primeFactorsList
-- Даны список l с l.prod = n и простота каждого его элемента.
-- Заключение l.Perm n.primeFactorsList означает совпадение списков
-- с точностью до перестановки, включая число повторений каждого множителя.
#check' Nat.primeFactorsList_unique

-- Нужно равенство показателей в одной точке p. rw заменяет функцию
-- (n^k).factorization на k • n.factorization по теореме о степени.
-- После применения к p остаётся равенство, следующее из определения
-- натурального скалярного умножения; rfl проверяет это вычислением.
example (n k p : ℕ) : (n^k).factorization p = k*n.factorization p := by
  rw [Nat.factorization_pow]; rfl
-- Дано hp : p.Prime; цель — показатель p в разложении p равен 1.
-- rw [hp.factorization] заменяет разложение функцией с единственной
-- ненулевой точкой p. simp вычисляет значение этой функции в её собственной точке.
example {p : ℕ} (hp : p.Prime) : p.factorization p = 1 := by
  rw [hp.factorization]; simp
-- Цель касается специального случая нуля. simp использует правило
-- о нулевой factorization и вычисляет значение нулевой функции в точке 2.
example : (0 : ℕ).factorization 2 = 0 := by simp

/- 1. valuation_product
Дано:
  {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ)
Докажи:
  (a*b).factorization p = a.factorization p + b.factorization p

-/
-- Моё прочтение:
-- a = a₁^α₁ * a₂^α₂ * ... * aₙ^αₙ
-- b = b₁^β₁ * b₂^β₂ * ... * bₙ^βₙ
-- (a * b) = p₁^γ₁ * p₂^γ₂ * ... * pₙ^γₙ
-- ⊢ γₖ = αₖ + βₖ при pₖ = aₖ = bₖ = p
-- Здесь напиши theorem valuation_product с собственными параметрами и доказательством.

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

end DrillLean.C05_NumberTheory.Lesson076
