import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.GroupsRings.Lesson100

/-!
Урок 100. Конечные группы, действия и образующие
Источник: Mathematics in Lean, C09 §9.1: Lagrange, Sylow, permutations, free/presented groups, actions, Cayley, orbit–stabilizer.
Перед началом: 98–99; конечные типы, Nat.card, эквивалентности и фактор-множества.

`Nat.card α` — конечная мощность (для бесконечного типа равна 0), поэтому конечность
нужно отслеживать отдельно. Индекс подгруппы даёт формулу Лагранжа.
Подгруппа имеет мощность 1 ровно когда она тривиальна; пересечение подгрупп
взаимно простых порядков тривиально, поскольку его порядок делит оба порядка.
`Finite G` хранит конечность, `Fintype G` — конечное перечисление элементов.
`[Fact p.Prime]` передаёт гипотезу p.Prime через поиск экземпляров; это не новое понятие простоты.
`Equiv.Perm X` — группа перестановок; произведение есть композиция.
`FreeGroup S` состоит из слов в буквах S и обратных. `FreeGroup.lift` продолжает
любое назначение образов букв до гомоморфизма. `PresentedGroup R` дополнительно
налагает слова-отношения r=1; `PresentedGroup.toGroup` требует проверить эти отношения.
`[MulAction G X]` задаёт действие g • x, с (g*h) • x = g • (h • x).
Орбита содержит достижимые точки, стабилизатор — элементы, фиксирующие точку.
Эквивалентность орбиты и смежных классов не требует нормальности стабилизатора.
Теоремы Силова, Кэли и порождение циклами здесь читаются и применяются как API;
их общие доказательства не выдаются за самостоятельную реконструкцию.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check Subgroup.index_mul_card
#check Subgroup.card_eq_one
#check Subgroup.inf_eq_bot_of_coprime
#check Sylow.exists_subgroup_card_pow_prime
#check Equiv.Perm.closure_isCycle
#check FreeGroup.lift
#check PresentedGroup.toGroup
#check MulAction.orbitEquivQuotientStabilizer
#check MulAction.selfEquivSigmaOrbits

variable {G X S : Type*} [Group G]
example (H : Subgroup G) : H.index * Nat.card H = Nat.card G := H.index_mul_card
example [MulAction G X] (g h : G) (x : X) : (g*h) • x = g • (h • x) := mul_smul g h x
noncomputable example (f : S → G) : FreeGroup S →* G := FreeGroup.lift f
noncomputable example : G ≃* (MulAction.toPermHom G G).range :=
  Equiv.Perm.subgroupOfMulAction G G

/- 1. lagrange_divisibility

Дано и точная цель (включая все дополнительные условия):
  (H : Subgroup G) : Nat.card H ∣ Nat.card G
Восстанови из формулы индекса, не копируя пример.
-/
-- Моё прочтение:
-- Здесь напиши theorem lagrange_divisibility с собственными параметрами и доказательством.

/- 2. prime_power_subgroup

Дано и точная цель (включая все дополнительные условия):
  [Finite G] (p n : ℕ) [Fact p.Prime] (h : p^n ∣ Nat.card G) : ∃ H : Subgroup G, Nat.card H = p^n
Применение теоремы Силова; поясни роль Fact.
-/
-- Моё прочтение:
-- Здесь напиши theorem prime_power_subgroup с собственными параметрами и доказательством.

/- 3. action_cancel

Дано и точная цель (включая все дополнительные условия):
  [MulAction G X] (g : G) (x : X) : g⁻¹ • (g • x) = x

-/
-- Моё прочтение:
-- Здесь напиши theorem action_cancel с собственными параметрами и доказательством.

/- 4. lift_letter

Дано и точная цель (включая все дополнительные условия):
  (f : S → G) (s : S) : FreeGroup.lift f (FreeGroup.of s) = f s

-/
-- Моё прочтение:
-- Здесь напиши theorem lift_letter с собственными параметрами и доказательством.

/- Проверка по памяти.
По памяти перечисли данные действия и условия спуска из PresentedGroup. Через неделю повтори action_cancel и №98.map_conjugate.
-/

end DrillLean.GroupsRings.Lesson100
