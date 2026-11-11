import Mathlib

set_option autoImplicit false

namespace DrillLean.Basics.Lesson62

/-!
Урок 62. Порядок и законы решётки

Цель: Отделить свойства решётки от дистрибутивности.
Перед началом: Lessons60–61; частичный порядок и универсальные свойства.
Источник: Mathematics in Lean, 2.5 Proving Facts about Algebraic Structures.

`[PartialOrder α]` включает антисимметрию, но не требует сравнимости всех пар.
`[Lattice α]` задаёт inf `⊓` и sup `⊔`. `DistribLattice` добавляет дистрибутивность.
`le_inf` собирает нижнюю границу, `sup_le` — верхнюю. `inf_le_left`, `le_sup_right` дают компоненты.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/



#check le_inf
#check inf_le_left
#check inf_le_right
#check sup_le
#check le_sup_left
#check inf_sup_left
#check sup_inf_left

example {α : Type*} [Lattice α] (a b c : α) (h : c ≤ a) (h' : c ≤ b) : c ≤ a ⊓ b := by
  exact le_inf h h'
example {α : Type*} [Lattice α] (a b c : α) : a ⊓ b ≤ a ⊔ c := by
  exact le_trans inf_le_left le_sup_left

/- 1. inf_symmetry
Дано:
  {α : Type*} [Lattice α] (a b : α)
Докажи:
  a ⊓ b = b ⊓ a
Используй определяющие неравенства и le_antisymm.
-/
-- Моё прочтение:
-- Здесь напиши theorem inf_symmetry со своими параметрами и доказательством.

/- 2. absorption
Дано:
  {α : Type*} [Lattice α] (a b : α)
Докажи:
  a ⊓ (a ⊔ b) = a

-/
-- Моё прочтение:
-- Здесь напиши theorem absorption со своими параметрами и доказательством.

/- 3. distribute_three
Дано:
  {α : Type*} [DistribLattice α] (a b c d : α)
Докажи:
  a ⊓ (b ⊔ c ⊔ d) = (a ⊓ b) ⊔ (a ⊓ c) ⊔ (a ⊓ d)

-/
-- Моё прочтение:
-- Здесь напиши theorem distribute_three со своими параметрами и доказательством.

/- 4. dual_distributivity
Дано:
  {α : Type*} [Lattice α] (a b c : α) (h : ∀ x y z : α, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z))
Докажи:
  a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c)
Итог: независимо восстанови двойственный закон, используя данную гипотезу h. Не добавляй DistribLattice.
-/
-- Моё прочтение:
-- Здесь напиши theorem dual_distributivity со своими параметрами и доказательством.

/- Проверка по памяти.
Почему решётка не обязана быть линейно упорядоченной?
Через неделю восстанови Lesson60.min_shift и найди его порядковую идею.
-/

end DrillLean.Basics.Lesson62
