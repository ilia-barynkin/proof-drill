import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.LinearAlgebra.Lesson107

/-!
Урок 107. Подпространства и линейная оболочка
Источник: Mathematics in Lean, C10 §10.2: submodule construction/lattice, span induction, complements/internal sums.
Перед началом: 105–106; подгруппы 99, включения, индукция.

`Submodule K V` — множество, содержащее 0 и замкнутое по + и скалярам.
`E` как тип — подпространство со своей структурой Module. `E ≤ F` — включение.
`E ⊓ F` — пересечение; `E ⊔ F` — суммы e+f; объединение недостаточно.
`Submodule.span K s` — наименьшее подпространство, содержащее s.
Чтобы распространить свойство с s на span s, проверь исходные элементы, 0, + и •:
это принцип `Submodule.span_induction`.
`IsCompl E F` означает E⊓F=⊥ и E⊔F=⊤. Для семейства независимость суммы
сильнее попарно нулевых пересечений! `DirectSum.IsInternal` утверждает биективность
канонического суммирования из внешней прямой суммы во всё пространство.
Цель: доказать минимальность оболочки и восстановить разложение суммы подпространств.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check Submodule.span_le
#check Submodule.subset_span
#check Submodule.span_induction
#check Submodule.mem_sup
#check DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
example (E : Submodule K V) {x y : V} (hx : x ∈ E) (hy : y ∈ E) (a : K) : x + a • y ∈ E :=
  E.add_mem hx (E.smul_mem a hy)
example (s : Set V) (E : Submodule K V) (h : s ⊆ E) : Submodule.span K s ≤ E :=
  Submodule.span_le.mpr h
example (E F : Submodule K V) (h : IsCompl E F) : E ⊔ F = ⊤ := h.sup_eq_top

/- 1. span_monotone

Дано и точная цель (включая все дополнительные условия):
  (s t : Set V) (h : s ⊆ t) : Submodule.span K s ≤ Submodule.span K t

-/
-- Моё прочтение:
-- Здесь напиши theorem span_monotone с собственными параметрами и доказательством.

/- 2. span_union

Дано и точная цель (включая все дополнительные условия):
  (s t : Set V) : Submodule.span K (s ∪ t) = Submodule.span K s ⊔ Submodule.span K t

-/
-- Моё прочтение:
-- Здесь напиши theorem span_union с собственными параметрами и доказательством.

/- 3. sum_decomposition

Дано и точная цель (включая все дополнительные условия):
  (E F : Submodule K V) (x : V) (hx : x ∈ E ⊔ F) : ∃ e ∈ E, ∃ f ∈ F, x = e+f
Сначала можно применить mem_sup; затем восстанови доказательство по span_induction как отдельное чтение.
-/
-- Моё прочтение:
-- Здесь напиши theorem sum_decomposition с собственными параметрами и доказательством.

/- 4. complement_intersection

Дано и точная цель (включая все дополнительные условия):
  (E F : Submodule K V) (h : IsCompl E F) (x : V) (he : x ∈ E) (hf : x ∈ F) : x = 0

-/
-- Моё прочтение:
-- Здесь напиши theorem complement_intersection с собственными параметрами и доказательством.

/- Проверка по памяти.
Назови четыре случая span_induction. Через три дня повтори sum_decomposition; объясни, почему три прямые на плоскости могут попарно пересекаться только в 0 и не давать прямую сумму.
-/

end DrillLean.LinearAlgebra.Lesson107
