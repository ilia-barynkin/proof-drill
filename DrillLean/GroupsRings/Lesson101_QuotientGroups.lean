import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.GroupsRings.Lesson101

/-!
Урок 101. Факторгруппа и разложение конечной группы
Источник: Mathematics in Lean, C09 §9.1: quotient groups, induced maps, first isomorphism theorem, finite product decomposition.
Перед началом: 98–100; отношение эквивалентности, ядро, нормальная подгруппа.

`G ⧸ N` всегда можно понимать как смежные классы; структура группы требует `[N.Normal]`.
`QuotientGroup.mk' N` — проекция. Чтобы φ спустилось в G/N, нужно N ≤ φ.ker.
`QuotientGroup.lift` строит спуск, `QuotientGroup.map` — отображение между факторами.
Первая теорема об изоморфизме: G/ker φ ≃* range φ.
Для конечной G и нормальных H,K условия H∩K={1} и |G|=|H||K| ведут к G≃H×K.
Ниже выделены проверяемые этапы: мощность фактора, инъективность пары проекций
и получение изоморфизма из уже доказанной биективности. Полная сборка G≃H×K
объяснена в README как маршрут чтения исходного доказательства.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check QuotientGroup.lift
#check QuotientGroup.map
#check QuotientGroup.quotientKerEquivRange
#check MonoidHom.ker_eq_bot_iff
#check MonoidHom.ker_prod
#check Nat.bijective_iff_injective_and_card

variable {G H : Type*} [Group G] [Group H]
noncomputable example (f : G →* H) : G ⧸ f.ker ≃* f.range :=
  QuotientGroup.quotientKerEquivRange f
example (N : Subgroup G) [N.Normal] (f : G →* H) (h : N ≤ f.ker) : G ⧸ N →* H :=
  QuotientGroup.lift N f h
example (N M : Subgroup G) [N.Normal] [M.Normal] (h : N = M) : G ⧸ N ≃* G ⧸ M :=
  QuotientGroup.quotientMulEquivOfEq h

/- 1. quotient_card

Дано и точная цель (включая все дополнительные условия):
  [Finite G] (N M : Subgroup G) (h : Nat.card G = Nat.card N * Nat.card M) : Nat.card (G ⧸ N) = Nat.card M

-/
-- Моё прочтение:
-- Здесь напиши theorem quotient_card с собственными параметрами и доказательством.

/- 2. projection_kills

Дано и точная цель (включая все дополнительные условия):
  (N : Subgroup G) [N.Normal] (x : G) (hx : x ∈ N) : QuotientGroup.mk' N x = 1

-/
-- Моё прочтение:
-- Здесь напиши theorem projection_kills с собственными параметрами и доказательством.

/- 3. pair_injective

Дано и точная цель (включая все дополнительные условия):
  (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ⊓ M = ⊥) : Function.Injective ((QuotientGroup.mk' N).prod (QuotientGroup.mk' M))

-/
-- Моё прочтение:
-- Здесь напиши theorem pair_injective с собственными параметрами и доказательством.

/- 4. iso_from_bijective

Дано и точная цель (включая все дополнительные условия):
  (f : G →* H) (h : Function.Bijective f) : ∃ e : G ≃* H, ∀ x, e x = f x

-/
-- Моё прочтение:
-- Здесь напиши theorem iso_from_bijective с собственными параметрами и доказательством.

/- Проверка по памяти.
Почему фактор-множество существует без нормальности, а факторгруппа — нет? Через неделю восстанови pair_injective и №99.map_mono.
-/

end DrillLean.GroupsRings.Lesson101
