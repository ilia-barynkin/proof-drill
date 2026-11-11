import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.LinearAlgebra.Lesson111

/-!
Урок 111. Базис, координаты и смена базиса
Источник: Mathematics in Lean, C10 §10.4: Basis.mk/repr, Finsupp, basisFun, linearCombination/constr, toMatrix, change of basis and determinant invariance.
Перед началом: 105–110; линейная независимость и порождение, конечный носитель.

`Module.Basis ι K V` — семейство базисных векторов B i и линейный изоморфизм
`B.repr : V ≃ₗ[K] ι →₀ K`. `→₀` означает функции с конечным носителем;
оно нужно даже для бесконечного базиса, поскольку линейные комбинации конечны.
`Basis.mk` строит базис из независимости и порождения; `Pi.basisFun` — стандартный
базис функций на конечном типе, `Finsupp.basisSingleOne` — стандартный базис →₀.
`B.constr K u` продолжает произвольные значения u i на базисе до линейного отображения.
`LinearMap.toMatrix B C f` имеет строки по C (цель) и столбцы по B (источник).
Смена координат должна согласовываться с композицией; определитель оператора
от выбора базиса не зависит. Последнее задание реконструирует этот результат.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check Module.Basis.mk
#check Module.Basis.sum_repr
#check Module.Basis.linearCombination_repr
#check Module.Basis.constr_basis
#check Module.Basis.ext
#check LinearMap.toMatrix_comp
#check LinearMap.toMatrix_mulVec_repr

open Module LinearMap Matrix
variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [DecidableEq ι]
example (B : Basis ι K V) (v : V) : Finsupp.linearCombination K B (B.repr v) = v :=
  B.linearCombination_repr v
example (B : Basis ι K V) (u : ι → W) (i : ι) : B.constr K u (B i) = u i :=
  B.constr_basis K u i
example [Finite ι] (v : ι → K) (i : ι) : (Pi.basisFun K ι).repr v i = v i := by simp

/- 1. basis_determines_map

Дано и точная цель (включая все дополнительные условия):
  (B : Basis ι K V) (f g : V →ₗ[K] W) (h : ∀ i, f (B i) = g (B i)) : f = g

-/
-- Моё прочтение:
-- Здесь напиши theorem basis_determines_map с собственными параметрами и доказательством.

/- 2. reconstruct_finite

Дано и точная цель (включая все дополнительные условия):
  [Fintype ι] (B : Basis ι K V) (v : V) : ∑ i, B.repr v i • B i = v

-/
-- Моё прочтение:
-- Здесь напиши theorem reconstruct_finite с собственными параметрами и доказательством.

/- 3. coordinate_action

Дано и точная цель (включая все дополнительные условия):
  [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Basis ι K V) (C : Basis κ K W) (f : V →ₗ[K] W) (v : V) : (toMatrix B C f) *ᵥ (B.repr v) = C.repr (f v)

-/
-- Моё прочтение:
-- Здесь напиши theorem coordinate_action с собственными параметрами и доказательством.

/- 4. det_basis_independent

Дано и точная цель (включая все дополнительные условия):
  [Fintype ι] (B C : Basis ι K V) (f : End K V) : (toMatrix B B f).det = (toMatrix C C f).det
Синтез. Разрешено ввести две матрицы перехода и доказать их взаимную обратимость.
-/
-- Моё прочтение:
-- Здесь напиши theorem det_basis_independent с собственными параметрами и доказательством.

/- Проверка по памяти.
По памяти укажи порядок базисов в toMatrix. Через неделю повтори coordinate_action и затем det_basis_independent, не подглядывая в промежуточные равенства.
-/

end DrillLean.LinearAlgebra.Lesson111
