import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.NumberTheory.Lesson72

/-!
Урок 72. Простой делитель и несократимая дробь

Цель: читать делимость как существование множителя и связать простоту с квадратом.
Предпосылки: натуральные числа, ∃, ∨, отрицание; ring и norm_num.
Nat.Coprime m n означает Nat.gcd m n = 1; p.Prime — простота в ℕ.
Из p ∣ a*b для простого p получается дизъюнкция, а не выбор одного множителя.
Сокращение a*b=a*c требует a≠0. Параметры заданий перечислены полностью.

Источник: Mathematics in Lean, разделы 5.1.
Разбор и рисунки: README.md; точные леммы: Cheatsheet.md.
Прочитай примеры, затем сам напиши сигнатуры theorem и доказательства.
-/

#check Nat.Prime.dvd_mul
#check Nat.Prime.dvd_of_dvd_pow
#check Nat.dvd_gcd
#check Nat.Coprime
#check mul_right_inj'

example {p a b : ℕ} (hp : p.Prime) (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := hp.dvd_mul.mp h
example {a b : ℕ} (h : 3*a = 3*b) : a=b := by omega
example : Nat.Coprime 12 7 := by norm_num

/- 1. prime_dvd_cube
Дано:
  {p m : ℕ} (hp : p.Prime) (h : p ∣ m^3)
Докажи:
  p ∣ m

-/
-- Моё прочтение:
-- Здесь напиши theorem prime_dvd_cube с собственными параметрами и доказательством.

/- 2. common_prime_impossible
Дано:
  {p m n : ℕ} (hp : p.Prime) (hm : p ∣ m) (hn : p ∣ n) (hc : m.Coprime n)
Докажи:
  False

-/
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

end DrillLean.NumberTheory.Lesson72
