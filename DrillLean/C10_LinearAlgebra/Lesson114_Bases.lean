import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.C10_LinearAlgebra.Lesson114

/-!
Урок 114. Базис, координаты и смена базиса
Источник: Mathematics in Lean, C10 §10.4: Basis.mk/repr, Finsupp, basisFun, linearCombination/constr, toMatrix, change of basis and determinant invariance.
Перед началом: 108–113; линейная независимость и порождение, конечный носитель.

Базис B : Module.Basis ι K V задаёт векторы B i : V и способ единственно
разложить каждый v : V в конечную линейную комбинацию этих векторов.
Его координатное отображение B.repr имеет тип V ≃ₗ[K] (ι →₀ K).
Символ →₀ обозначает функции с конечным носителем: лишь конечное число
коэффициентов отличны от нуля. Даже при бесконечном ι каждый отдельный
вектор имеет конечное разложение; бесконечный ряд здесь не используется.

(B.repr v) i — скаляр, а B i — вектор. Finsupp.linearCombination K B
собирает вектор из конечного набора скаляров. Поэтому равенство
linearCombination_repr утверждает обратимость перехода к координатам:
восстановление по координатам возвращает исходный v.

Basis.mk строит базис из доказательств линейной независимости семейства
и порождения всего пространства. Pi.basisFun — стандартный базис функций
на конечном типе индексов; Finsupp.basisSingleOne играет эту роль для →₀.
Чтобы задать линейное отображение из V, достаточно назначить значения
u i на базисных векторах: B.constr K u продолжает их линейно на всё V.

Для f : V →ₗ[K] W матрица LinearMap.toMatrix B C f использует базис B
в источнике и C в цели. Столбец i содержит координаты f (B i) по C;
поэтому строки индексируются базисом цели, столбцы — базисом источника.
Теоремы ниже связывают вычисление f с умножением матрицы на координаты
и согласуют порядок композиции с порядком матричного произведения.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

-- Basis.mk принимает независимость семейства v и доказательство
-- ⊤ ≤ span K (Set.range v). Последнее означает, что семейство порождает всё V.
#check Module.Basis.mk
-- sum_repr восстанавливает v суммой (B.repr v) i • B i
-- по всему конечному типу индексов; поэтому в её типе есть Fintype ι.
#check Module.Basis.sum_repr
-- linearCombination_repr использует конечный носитель координат
-- и работает также при бесконечном типе индексов базиса.
#check Module.Basis.linearCombination_repr
-- constr_basis утверждает, что построенное по значениям u отображение
-- на базисном векторе B i возвращает именно u i.
#check Module.Basis.constr_basis
-- Basis.ext получает равенство значений двух линейных отображений
-- на каждом B i и заключает равенство отображений на всём пространстве.
#check Module.Basis.ext
-- toMatrix_comp выражает матрицу композиции через произведение матриц.
-- Базис промежуточного пространства согласует соседние размеры.
#check LinearMap.toMatrix_comp
-- toMatrix_mulVec_repr утверждает, что матрица f, умноженная
-- на координаты x по базису источника, даёт координаты f x по базису цели.
#check LinearMap.toMatrix_mulVec_repr

open Module LinearMap Matrix
variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [DecidableEq ι]
-- B.repr v — конечный набор коэффициентов. После передачи его
-- в linearCombination K B получается исходный вектор по теореме
-- B.linearCombination_repr v; её заключение совпадает с целью.
example (B : Basis ι K V) (v : V) : Finsupp.linearCombination K B (B.repr v) = v :=
  B.linearCombination_repr v
-- u назначает значения базисным векторам, а B.constr K u строит линейную
-- функцию. Лемма B.constr_basis K u i проверяет её на конкретном B i
-- и возвращает равенство с заданным u i.
example (B : Basis ι K V) (u : ι → W) (i : ι) : B.constr K u (B i) = u i :=
  B.constr_basis K u i
-- В стандартном базисе пространства функций координата с индексом i
-- совпадает со значением функции v i. simp использует правила repr
-- для Pi.basisFun; условие Finite ι обеспечивает существование этого базиса.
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

end DrillLean.C10_LinearAlgebra.Lesson114
