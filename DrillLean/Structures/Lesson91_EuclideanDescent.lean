import Mathlib

set_option autoImplicit false

namespace DrillLean.Structures.Lesson91

/-!
Урок 91. Евклидово убывание и его последствия
Источник: Mathematics in Lean, §7.3.
https://leanprover-community.github.io/mathematics_in_lean/C07_Structures.html

Цель: связать оценку нормы, евклидову структуру и абстрактную теорему о простых.
Математика: остаток r=x−yq; N(zw)=N(z)N(w), N(y)>0 при y≠0.
Ключ оценки: N(r)N(y) ≤ (N(y)/2)N(y), затем сокращение на положительную N(y).
Lean: уроки 89–90; ↔.mp берёт прямое следствие, ↔.mpr — обратное.
EuclideanDomain хранит quotient/remainder и хорошо основанное отношение, не обязательно
единственную конкретную норму. Здесь measure (Int.natAbs ∘ Zsqrtd.norm) даёт меру в ℕ.
Длинный переход от двух centered_bound к norm_mod_lt разбирается в README и исходнике;
это чтение подготовленного доказательства. Ниже norm_mod_lt применяется из mathlib.
Prime z означает: z≠0, z не обратим и делимость произведения даёт делимость множителя.
Irreducible z означает неразложимость на два необратимых множителя. В произвольном
кольце это не эквивалентные понятия; здесь используется EuclideanDomain.

Сначала выполни примеры. Для каждого задания напиши своё прочтение условия,
затем собственную сигнатуру и доказательство/определение. Все условия указаны явно.
Автоматизация разрешена; не подменяй требуемую конструкцию другой с тем же типом.
Файлы независимы: незаконченные задания предыдущего урока не нужны для импорта.
-/

#check GaussianInt.norm_mod_lt
#check GaussianInt.natAbs_norm_mod_lt
#check GaussianInt.norm_le_norm_mul_left
#check EuclideanDomain.mod_add_div
#check irreducible_iff_prime

example (x y : GaussianInt) : x % y = x - y * (x / y) :=
  GaussianInt.mod_def x y
example (a b : ℤ) (hb : 0 < b) (h : a*b ≤ (b/2)*b) : a < b := by
  have ha : a ≤ b/2 := le_of_mul_le_mul_right h hb
  have hhalf : b/2 < b := by omega
  exact lt_of_le_of_lt ha hhalf
example (z : GaussianInt) (hz : Prime z) : Irreducible z :=
  irreducible_iff_prime.mpr hz

/- 1. gaussian_division
Дано: (x y : GaussianInt) (hy : y ≠ 0)
Докажи: ∃ q r : GaussianInt, x = y*q+r ∧ r.norm < y.norm

-/
-- Моё прочтение:
-- Здесь напиши theorem gaussian_division с собственной сигнатурой.

/- 2. natural_descent
Дано: (x y : GaussianInt) (hy : y ≠ 0)
Докажи: (x % y).norm.natAbs < y.norm.natAbs

-/
-- Моё прочтение:
-- Здесь напиши theorem natural_descent с собственной сигнатурой.

/- 3. multiplication_not_decreasing
Дано: (x y : GaussianInt) (hy : y ≠ 0)
Докажи: ¬ (x*y).norm.natAbs < x.norm.natAbs

-/
-- Моё прочтение:
-- Здесь напиши theorem multiplication_not_decreasing с собственной сигнатурой.

/- 4. irreducible_divides_product
Дано: (p a b : GaussianInt) (hp : Irreducible p) (h : p ∣ a*b)
Докажи: p ∣ a ∨ p ∣ b

-/
-- Моё прочтение:
-- Здесь напиши theorem irreducible_divides_product с собственной сигнатурой.

/- Проверка по памяти. Синтез: объясни путь от двух целых координат к последнему заданию. Через неделю заново выпиши gaussian_division и отдельно укажи, где нужен y≠0. -/

end DrillLean.Structures.Lesson91
