import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.LinearAlgebra.Lesson110

/-!
Урок 110. Матрицы как функции и как операторы
Источник: Mathematics in Lean, C10 §10.4: concrete matrices, vectors, mulVec/vecMul, transpose, determinant, trace, inverse, Vandermonde.
Перед началом: 105–106; конечные индексы, суммы, поле и обратимость.

`Matrix m n K` — функции m→n→K. Но матричное произведение использует конечную сумму,
а умножение обычных функций — поточечное. Аннотация типа меняет смысл `*`!
`![a,b]` задаёт вектор, `!![a,b;c,d]` — матрицу. `A *ᵥ v` — действие слева,
`v ᵥ* A` — справа; `⬝ᵥ` — скалярное произведение, `Aᵀ` — транспонирование.
Для квадратной конечной матрицы определены det, trace и невырожденная обратная.
Запись A⁻¹ существует и без доказательства det≠0, но закон A⁻¹*A=1 требует обратимости.
`Matrix.vandermonde v` имеет элементы vᵢ^j и связывает значения многочлена с коэффициентами.
Цель: проверить одно точное матричное вычисление и его смысл как линейного действия.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check Matrix.mulVec
#check Matrix.vecMul
#check Matrix.det_fin_two
#check Matrix.det_mul
#check Matrix.inv_def
#check Matrix.invertibleOfIsUnitDet
#check Matrix.vandermonde

open Matrix
example : (!![1,2;3,4] : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1,1] = ![3,7] := by
  ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
example : (!![1,2;3,4] : Matrix (Fin 2) (Fin 2) ℤ).det = -2 := by norm_num
example : (!![1,2;3,4] : Matrix (Fin 2) (Fin 2) ℤ).trace = 5 := by norm_num
example {n : ℕ} (v : Fin n → ℝ) : Matrix.vandermonde v = Matrix.of (fun i j : Fin n => v i ^ (j : ℕ)) := rfl

/- 1. matrix_product

Дано и точная цель (включая все дополнительные условия):
   : (!![1,2;0,1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1,0;3,1] = !![7,2;3,1]

-/
-- Моё прочтение:
-- Здесь напиши theorem matrix_product с собственными параметрами и доказательством.

/- 2. matrix_vector

Дано и точная цель (включая все дополнительные условия):
   : (!![2,0;0,3] : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![4,5] = ![8,15]

-/
-- Моё прочтение:
-- Здесь напиши theorem matrix_vector с собственными параметрами и доказательством.

/- 3. transpose_twice

Дано и точная цель (включая все дополнительные условия):
  (A : Matrix (Fin 2) (Fin 3) ℚ) : Aᵀᵀ = A

-/
-- Моё прочтение:
-- Здесь напиши theorem transpose_twice с собственными параметрами и доказательством.

/- 4. inverse_check

Дано и точная цель (включая все дополнительные условия):
   : (!![1,2;3,4] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * !![1,2;3,4] = 1

-/
-- Моё прочтение:
-- Здесь напиши theorem inverse_check с собственными параметрами и доказательством.

/- Проверка по памяти.
Сравни типы Matrix (Fin 2) (Fin 2) ℤ и Fin 2→Fin 2→ℤ: где изменится экземпляр умножения? Через три дня повтори inverse_check с объяснением det≠0.
-/

end DrillLean.LinearAlgebra.Lesson110
