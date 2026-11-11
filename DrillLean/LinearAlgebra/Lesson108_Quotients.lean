import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.LinearAlgebra.Lesson108

/-!
Урок 108. Ядро, образ и факторпространство
Источник: Mathematics in Lean, C10 §10.2: map/comap adjunction, ker/range, quotients, correspondence theorem.
Перед началом: 105–107; факторгруппы 101, биективность.

`E.map f` — образ, `F.comap f` — прообраз подпространства. Связь map E ≤ F ↔ E ≤ comap F
переносит задачу об образе в исходное пространство.
`f.ker` — решения f v=0; `f.range` — значения f. Инъективность равносильна ker=⊥,
сюръективность — range=⊤. `E.mkQ` отображает V в V ⧸ E, имеет ядро E и полный образ.
`E.liftQ f h` существует, если E≤ker f; `E.mapQ F f h` — если f(E)⊆F.
`f.quotKerEquivRange` — первая теорема об изоморфизме для линейных отображений.
Подпространства V/E соответствуют подпространствам V, содержащим E; два последних
задания проверяют обратимость map/comap — содержательное ядро этого соответствия.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check Submodule.mem_map
#check Submodule.mem_comap
#check LinearMap.ker_eq_bot
#check LinearMap.range_eq_top
#check Submodule.map_comap_eq
#check Submodule.comap_map_eq

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]
example (E : Submodule K V) : LinearMap.ker E.mkQ = E := E.ker_mkQ
example (E : Submodule K V) (f : V →ₗ[K] W) (h : E ≤ f.ker) : V ⧸ E →ₗ[K] W := E.liftQ f h
noncomputable example (f : V →ₗ[K] W) : (V ⧸ f.ker) ≃ₗ[K] f.range := f.quotKerEquivRange

/- 1. map_comap_adjunction

Дано и точная цель (включая все дополнительные условия):
  (f : V →ₗ[K] W) (E : Submodule K V) (F : Submodule K W) : E.map f ≤ F ↔ E ≤ F.comap f

-/
-- Моё прочтение:
-- Здесь напиши theorem map_comap_adjunction с собственными параметрами и доказательством.

/- 2. injective_kernel

Дано и точная цель (включая все дополнительные условия):
  (f : V →ₗ[K] W) (h : f.ker = ⊥) : Function.Injective f

-/
-- Моё прочтение:
-- Здесь напиши theorem injective_kernel с собственными параметрами и доказательством.

/- 3. quotient_map_comap

Дано и точная цель (включая все дополнительные условия):
  (E : Submodule K V) (F : Submodule K (V ⧸ E)) : (F.comap E.mkQ).map E.mkQ = F

-/
-- Моё прочтение:
-- Здесь напиши theorem quotient_map_comap с собственными параметрами и доказательством.

/- 4. quotient_comap_map

Дано и точная цель (включая все дополнительные условия):
  (E F : Submodule K V) (h : E ≤ F) : (F.map E.mkQ).comap E.mkQ = F

-/
-- Моё прочтение:
-- Здесь напиши theorem quotient_comap_map с собственными параметрами и доказательством.

/- Проверка по памяти.
По памяти сформулируй условие liftQ. Через неделю повтори обе стороны соответствия и сравни №103.residues_injective с injective_kernel.
-/

end DrillLean.LinearAlgebra.Lesson108
