import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.C09_GroupsRings.Lesson104

/-!
Урок 104. Факторгруппа и разложение конечной группы
Источник: Mathematics in Lean, C09 §9.1: quotient groups, induced maps, first isomorphism theorem, finite product decomposition.
Перед началом: 101–103; отношение эквивалентности, ядро, нормальная подгруппа.

Пусть [Group G] и N : Subgroup G. Тип G ⧸ N состоит из смежных классов:
несколько элементов G представляют один элемент этого типа. Чтобы умножение
классов было корректно определено независимо от представителей, нужна
нормальность. Она передаётся как [N.Normal]; только тогда фактор получает
структуру группы. QuotientGroup.mk' N — гомоморфизм проекции G →* G ⧸ N.

Для f : G →* H условие N ≤ f.ker означает: каждый элемент N отображается
в 1. Оно гарантирует, что f принимает одинаковые значения на представителях
одного класса. QuotientGroup.lift получает доказательство этого условия
и строит гомоморфизм G ⧸ N →* H. Здесь спускается сама функция;
её источник меняется с элементов G на классы по N.

Если факторизуется и цель, достаточно, чтобы f переводило N в подгруппу M:
условие имеет вид N ≤ M.comap f. QuotientGroup.map тогда возвращает
G ⧸ N →* H ⧸ M. Обе подгруппы должны быть нормальными.

Первая теорема об изоморфизме возвращает G ⧸ f.ker ≃* f.range.
Ядро гомоморфизма нормально автоматически. Справа стоит подтип значений f,
поэтому утверждение не предполагает, что f сюръективно на всё H.

При работе с мощностями учитывай конечность: Nat.card бесконечного типа
равно 0. Критерий биективности по инъективности и равенству мощностей ниже
требует конечности целевого типа. Проверяй такие условия в типе теоремы,
прежде чем интерпретировать численное равенство как подсчёт элементов.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

-- lift принимает N, гомоморфизм f и доказательство N ≤ f.ker;
-- нормальность N передаётся отдельным экземпляром класса.
#check QuotientGroup.lift
-- map принимает N, M, f и доказательство N ≤ M.comap f.
-- Последнее означает, что значения f на N лежат в M.
#check QuotientGroup.map
-- quotientKerEquivRange строит изоморфизм фактора по ядру с образом f.
#check QuotientGroup.quotientKerEquivRange
-- ker_eq_bot_iff связывает равенство f.ker = ⊥ с инъективностью f:
-- у инъективного гомоморфизма только единица может переходить в единицу.
#check MonoidHom.ker_eq_bot_iff
-- ker_prod — равенство ядра отображения x ↦ (f x, g x)
-- пересечению f.ker ⊓ g.ker: обе координаты должны быть единицами.
#check MonoidHom.ker_prod
-- При конечной цели биективность функции равносильна инъективности
-- вместе с равенством Nat.card источника и цели.
#check Nat.bijective_iff_injective_and_card

variable {G H : Type*} [Group G] [Group H]
-- Дан f, а цель — построить объект изоморфизма. quotientKerEquivRange f
-- имеет ровно тип G ⧸ f.ker ≃* f.range; готовый результат включает обратную функцию.
noncomputable example (f : G →* H) : G ⧸ f.ker ≃* f.range :=
  QuotientGroup.quotientKerEquivRange f
-- В условии h : N ≤ f.ker уже доказана допустимость спуска. lift N f h
-- использует h для корректности на классах и возвращает G ⧸ N →* H.
example (N : Subgroup G) [N.Normal] (f : G →* H) (h : N ≤ f.ker) : G ⧸ N →* H :=
  QuotientGroup.lift N f h
-- h : N = M утверждает равенство самих подгрупп. quotientMulEquivOfEq h
-- переносит классы между двумя записями одного фактора и сохраняет умножение.
-- Нормальность обеих подгрупп обеспечивает групповые структуры источника и цели.
example (N M : Subgroup G) [N.Normal] [M.Normal] (h : N = M) : G ⧸ N ≃* G ⧸ M :=
  QuotientGroup.quotientMulEquivOfEq h

/- 1. quotient_card

Дано и точная цель (включая все дополнительные условия):
  [Finite G] (N M : Subgroup G) (h : Nat.card G = Nat.card N * Nat.card M) : Nat.card (G ⧸ N) = Nat.card M

-/


/- 2. projection_kills

Дано и точная цель (включая все дополнительные условия):
  (N : Subgroup G) [N.Normal] (x : G) (hx : x ∈ N) : QuotientGroup.mk' N x = 1

-/


/- 3. pair_injective

Дано и точная цель (включая все дополнительные условия):
  (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ⊓ M = ⊥) : Function.Injective ((QuotientGroup.mk' N).prod (QuotientGroup.mk' M))

-/


/- 4. iso_from_bijective

Дано и точная цель (включая все дополнительные условия):
  (f : G →* H) (h : Function.Bijective f) : ∃ e : G ≃* H, ∀ x, e x = f x

-/


/- Проверка по памяти.
Почему фактор-множество существует без нормальности, а факторгруппа — нет? Через неделю восстанови pair_injective и №102.map_mono.
-/

end DrillLean.C09_GroupsRings.Lesson104
