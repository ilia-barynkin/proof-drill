import Mathlib

set_option autoImplicit false

namespace DrillLean.Hierarchies.Lesson97

/-!
Урок 97. Факторизация коммутативного моноида
Источник: Mathematics in Lean, §8.3.
https://leanprover-community.github.io/mathematics_in_lean/C08_Hierarchies.html

Цель: собрать отношение эквивалентности и перенести умножение на классы.
Математика: x ~ y, если существуют u,v∈N с xu=yv. Коммутативность нужна,
чтобы перемножать свидетелей и переносить произведение на классы.
Lean: Setoid M хранит r : M → M → Prop и iseqv : Equivalence r.
Equivalence состоит из refl, symm, trans. Quotient S — тип классов по S.
Quotient.mk S x строит класс; Quotient.sound превращает S.r x y в равенство классов.
Quotient.map₂ f h требует доказательства h независимости от двух представителей.
В lambda-обёртке fun {_ _} ha {_ _} hb => ... скобки {_ _} обозначают неявные
представители; ha и hb — доказательства отношений. Это адаптирует порядок аргументов h.
Quotient.inductionOn / inductionOn₂ / inductionOn₃ позволяют доказать свойство классов,
проверив представителей. В примере lift вычисляет функцию классов по представителю.
HasQuotient — класс, назначающий нотацию M ⧸ N; Unicode ⧸ отличается от /.
В заданиях используем явный Quotient S, чтобы отделить содержание от нотации.
Последняя задача даёт Monoid для любого подходящего S; подставив balance_setoid
и balanced_product, получишь фактор по N. Предыдущие результаты можно использовать.

Сначала выполни примеры. Для каждого задания напиши своё прочтение условия,
затем собственную сигнатуру и доказательство/определение. Все условия указаны явно.
Автоматизация разрешена; не подменяй требуемую конструкцию другой с тем же типом.
Файлы независимы: незаконченные задания предыдущего урока не нужны для импорта.
-/

def Balanced {M : Type*} [CommMonoid M] (N : Submonoid M) (x y : M) : Prop :=
  ∃ u ∈ N, ∃ v ∈ N, x*u=y*v

#check Quotient.sound
#check Quotient.map₂
#check Quotient.inductionOn₃
#check HasQuotient

example {M : Type*} [CommMonoid M] (N : Submonoid M) (x : M) : Balanced N x x :=
  ⟨1, N.one_mem, 1, N.one_mem, rfl⟩
example {M : Type*} [CommMonoid M] (N : Submonoid M) (x y : M)
    (h : Balanced N x y) : Balanced N y x := by
  rcases h with ⟨u, hu, v, hv, h⟩
  exact ⟨v, hv, u, hu, h.symm⟩

def quotientMul {M : Type*} [Mul M] (S : Setoid M)
    (h : ∀ a a' b b', S.r a a' → S.r b b' → S.r (a*b) (a'*b')) :
    Quotient S → Quotient S → Quotient S := Quotient.map₂ (· * ·) (fun {_ _} ha {_ _} hb => h _ _ _ _ ha hb)

example {M : Type*} (S : Setoid M) (f : M → ℕ)
    (h : ∀ a b, S.r a b → f a=f b) (x : M) :
    Quotient.lift f h (Quotient.mk S x) = f x := rfl

example {M : Type*} [Monoid M] (S : Setoid M)
    (h : ∀ a a' b b', S.r a a' → S.r b b' → S.r (a*b) (a'*b'))
    (x : Quotient S) : quotientMul S h (Quotient.mk S 1) x = x := by
  induction x using Quotient.inductionOn with
  | h a => change Quotient.mk S (1*a) = Quotient.mk S a; rw [one_mul]

/- 1. balanced_transitive
Дано: {M : Type*} [CommMonoid M] (N : Submonoid M) (x y z : M) (hxy : Balanced N x y) (hyz : Balanced N y z)
Докажи: Balanced N x z

-/
-- Моё прочтение:
-- Здесь напиши theorem balanced_transitive с собственной сигнатурой.

/- 2. balance_setoid
Дано: {M : Type*} [CommMonoid M] (N : Submonoid M)
Построй объект типа: Setoid M
Поле r обязано быть Balanced N. Можно использовать balanced_transitive.
-/
-- Моё прочтение:
-- Здесь напиши def balance_setoid с собственной сигнатурой.

/- 3. balanced_product
Дано: {M : Type*} [CommMonoid M] (N : Submonoid M) (x x' y y' : M) (hx : Balanced N x x') (hy : Balanced N y y')
Докажи: Balanced N (x*y) (x'*y')

-/
-- Моё прочтение:
-- Здесь напиши theorem balanced_product с собственной сигнатурой.

/- 4. quotient_monoid
Дано: {M : Type*} [Monoid M] (S : Setoid M) (h : ∀ a a' b b', S.r a a' → S.r b b' → S.r (a*b) (a'*b'))
Построй объект типа: Monoid (Quotient S)
mul обязано быть quotientMul S h, one обязано быть Quotient.mk S 1. Нельзя выбирать другую структуру на том же типе.
-/
-- Моё прочтение:
-- Здесь напиши def quotient_monoid с собственной сигнатурой.

/- Проверка по памяти. Через неделю собери фактор по N: отношение → Setoid → совместимость → Monoid. Укажи два места применения коммутативности и почему итоговая задача требует лишь Monoid M. -/

end DrillLean.Hierarchies.Lesson97
