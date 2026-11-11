import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.GroupsRings.Lesson104

/-!
Урок 104. Алгебры, многочлены и корни
Источник: Mathematics in Lean, C09 §9.2: algebras, polynomial coefficients/degrees/evaluation/roots, complex roots, multivariate polynomials.
Перед началом: 102–103; конечные суммы, поле, степень и корень многочлена.

`[Algebra R A]` согласует вложение скаляров R в кольцо A и действие r • a.
`R[X]` — формальные многочлены; X — переменная, C r — постоянный многочлен.
`p.coeff n` — коэффициент, `degree` допускает −∞ для нуля; `natDegree 0 = 0`.
Поэтому аддитивность natDegree при умножении требует ненулевых множителей
и отсутствия делителей нуля. `eval x` подставляет x из R; `eval₂ f x` сначала
переносит коэффициенты по f; `aeval a` использует Algebra и даёт гомоморфизм алгебр.
`roots` — мультимножество корней с кратностями. `aroots p ℂ` ищет комплексные корни
многочлена с вещественными коэффициентами. `MvPolynomial (Fin 2) ℝ` имеет две переменные.
Цель: связать формальную запись, вычисление и утверждение о корне, сохраняя условия.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check Polynomial.natDegree_mul
#check Polynomial.degree_mul
#check Polynomial.natDegree_comp
#check Polynomial.roots_X_sub_C
#check Polynomial.eval₂
#check Polynomial.aroots
#check MvPolynomial.eval

open Polynomial
variable {R : Type*} [CommRing R]
example (r : R) : (X - C r).eval r = 0 := by simp
example (r : R) : (X + C r)*(X - C r) = X^2 - C (r^2) := by rw [C.map_pow]; ring
example : aeval Complex.I (X^2 + 1 : ℝ[X]) = 0 := by simp
example : IsAlgClosed ℂ := inferInstance
noncomputable def circle : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1

/- 1. linear_root

Дано и точная цель (включая все дополнительные условия):
  (r : R) : Polynomial.IsRoot (X - C r) r

-/
-- Моё прочтение:
-- Здесь напиши theorem linear_root с собственными параметрами и доказательством.

/- 2. double_root

Дано и точная цель (включая все дополнительные условия):
  [IsDomain R] (r : R) : ((X - C r)^2).roots = 2 • {r}

-/
-- Моё прочтение:
-- Здесь напиши theorem double_root с собственными параметрами и доказательством.

/- 3. degree_product

Дано и точная цель (включая все дополнительные условия):
  [IsDomain R] (p q : R[X]) (hp : p ≠ 0) (hq : q ≠ 0) : (p*q).natDegree = p.natDegree + q.natDegree

-/
-- Моё прочтение:
-- Здесь напиши theorem degree_product с собственными параметрами и доказательством.

/- 4. circle_point

Дано и точная цель (включая все дополнительные условия):
   : MvPolynomial.eval ![0,1] circle = 0

-/
-- Моё прочтение:
-- Здесь напиши theorem circle_point с собственными параметрами и доказательством.

/- Проверка по памяти.
Что меняется при переходе от eval к aeval? Через неделю повтори degree_product с полным списком условий; подготовь определение aeval для урока 109.
-/

end DrillLean.GroupsRings.Lesson104
