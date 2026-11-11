import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.GroupsRings.Lesson99

/-!
Урок 99. Подгруппа как множество и как группа
Источник: Mathematics in Lean, C09 §9.1: subgroups, lattice, conjugation, map/comap, kernel/range.
Перед началом: 98; множества, образы, прообразы, порядок включения.

`Subgroup G` хранит множество и замкнутость относительно 1, умножения и обратного.
`x ∈ S` — принадлежность, `S ≤ T` — включение, а `S` в позиции типа — подтип элементов.
`⊥` содержит только 1; `⊤` — всю группу. `S ⊓ T` — пересечение,
`S ⊔ T` — подгруппа, порождённая объединением; само объединение может быть незамкнуто.
`S.map f` содержит значения f на S; `T.comap f` содержит x с f x ∈ T.
`f.ker` — прообраз единицы, `f.range` — образ всей группы.
Сопряжение x*h*x⁻¹ переносит подгруппу; ниже проверяется замкнутость носителя,
а построение полной структуры остаётся дополнительным самостоятельным продолжением.
Цель: доказать согласованность образов/прообразов с порядком и композицией.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check Subgroup.mem_map
#check Subgroup.mem_comap
#check Subgroup.sup_eq_closure
#check MonoidHom.mem_ker
#check MonoidHom.mem_range

variable {G H K : Type*} [Group G] [Group H] [Group K]
example (S : Subgroup G) {x y : G} (hx : x ∈ S) (hy : y ∈ S) : x * y⁻¹ ∈ S :=
  S.mul_mem hx (S.inv_mem hy)
example (f : G →* H) (S : Subgroup G) {x : G} (hx : x ∈ S) : f x ∈ S.map f :=
  ⟨x, hx, rfl⟩
example (x a b : G) : (x * a * x⁻¹) * (x * b * x⁻¹) = x * (a * b) * x⁻¹ := by group

/- 1. comap_mono

Дано и точная цель (включая все дополнительные условия):
  (f : G →* H) (S T : Subgroup H) (h : S ≤ T) : S.comap f ≤ T.comap f

-/
-- Моё прочтение:
-- Здесь напиши theorem comap_mono с собственными параметрами и доказательством.

/- 2. map_mono

Дано и точная цель (включая все дополнительные условия):
  (f : G →* H) (S T : Subgroup G) (h : S ≤ T) : S.map f ≤ T.map f

-/
-- Моё прочтение:
-- Здесь напиши theorem map_mono с собственными параметрами и доказательством.

/- 3. map_composition

Дано и точная цель (включая все дополнительные условия):
  (f : G →* H) (g : H →* K) (S : Subgroup G) : S.map (g.comp f) = (S.map f).map g

-/
-- Моё прочтение:
-- Здесь напиши theorem map_composition с собственными параметрами и доказательством.

/- 4. conjugate_closed

Дано и точная цель (включая все дополнительные условия):
  (x : G) (S : Subgroup G) (a b : G) (ha : ∃ h ∈ S, a = x*h*x⁻¹) (hb : ∃ h ∈ S, b = x*h*x⁻¹) : ∃ h ∈ S, a*b = x*h*x⁻¹

-/
-- Моё прочтение:
-- Здесь напиши theorem conjugate_closed с собственными параметрами и доказательством.

/- Проверка по памяти.
Без файла объясни различие ⊔ и объединения. Через три дня восстанови map_composition и сравни с образом композиции из урока 47.
-/

end DrillLean.GroupsRings.Lesson99
