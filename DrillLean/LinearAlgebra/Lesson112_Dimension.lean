import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.LinearAlgebra.Lesson112

/-!
Урок 112. Размерность и обязательное пересечение
Источник: Mathematics in Lean, C10 §10.4: finrank, finite bases, dimension formula, rank/cardinal universes.
Перед началом: 107–111; конечные мощности, кардиналы как мощность произвольного типа.

`Module.finrank K V : ℕ` — конечная размерность, но для бесконечного ранга возвращает 0.
Поэтому выводы о положительности требуют `[FiniteDimensional K V]`.
Размерность зависит от поля: dimℂ ℂ=1, dimℝ ℂ=2.
Конечный базис даёт FiniteDimensional; в конечномерном пространстве любой базис
имеет конечный тип индексов. `Module.rank K V : Cardinal` работает и в бесконечном случае.
При сравнении базисов из разных universes нужен `Cardinal.lift`, который меняет
уровень представления кардинала, но не математическую мощность.
Формула dim(E+F)+dim(E∩F)=dim E+dim F даёт принцип:
если dim E+dim F>dim V, то E∩F содержит ненулевой вектор.
Цель: вывести этот геометрический результат, проверяя конечномерность на каждом шаге.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check Module.finrank_fin_fun
#check Module.finrank_self
#check Complex.finrank_real_complex
#check Module.Basis.finiteDimensional_of_finite
#check Module.finrank_pos_iff
#check Submodule.finrank_sup_add_finrank_inf_eq
#check mk_eq_mk_of_basis
#check Module.finrank_eq_rank

open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
example (n : ℕ) : finrank K (Fin n → K) = n := finrank_fin_fun K
example : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
example [FiniteDimensional K V] (E F : Submodule K V) :
    finrank K (E ⊔ F : Submodule K V) + finrank K (E ⊓ F : Submodule K V) = finrank K E + finrank K F :=
  Submodule.finrank_sup_add_finrank_inf_eq E F
example [FiniteDimensional K V] : (finrank K V : Cardinal) = Module.rank K V := finrank_eq_rank K V

/- 1. plane_dimension

Дано и точная цель (включая все дополнительные условия):
   : finrank ℚ (Fin 2 → ℚ) = 2

-/
-- Моё прочтение:
-- Здесь напиши theorem plane_dimension с собственными параметрами и доказательством.

/- 2. subspace_bound

Дано и точная цель (включая все дополнительные условия):
  [FiniteDimensional K V] (E : Submodule K V) : finrank K E ≤ finrank K V

-/
-- Моё прочтение:
-- Здесь напиши theorem subspace_bound с собственными параметрами и доказательством.

/- 3. finite_basis_gives_dimension

Дано и точная цель (включая все дополнительные условия):
  {ι : Type*} [Finite ι] (B : Basis ι K V) : FiniteDimensional K V

-/
-- Моё прочтение:
-- Здесь напиши theorem finite_basis_gives_dimension с собственными параметрами и доказательством.

/- 4. intersection_nontrivial

Дано и точная цель (включая все дополнительные условия):
  [FiniteDimensional K V] (E F : Submodule K V) (h : finrank K V < finrank K E + finrank K F) : Nontrivial (E ⊓ F : Submodule K V)
Синтез. Проговори смысл Nontrivial для подпространства, прежде чем использовать числовое неравенство.
-/
-- Моё прочтение:
-- Здесь напиши theorem intersection_nontrivial с собственными параметрами и доказательством.

/- Проверка по памяти.
Назови два разных смысла finrank=0. Через неделю повтори intersection_nontrivial; через месяц начни с №107.sum_decomposition и восстанови весь путь до формулы размерностей.
-/

end DrillLean.LinearAlgebra.Lesson112
