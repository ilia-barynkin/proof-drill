import Mathlib

set_option autoImplicit false

namespace DrillLean.Hierarchies.Lesson96

/-!
Урок 96. Подобъекты: множество, тип и решётка
Источник: Mathematics in Lean, §8.3.
https://leanprover-community.github.io/mathematics_in_lean/C08_Hierarchies.html

Цель: различать множество элементов, структуру подобъекта и тип его элементов.
Математика: подмоноид содержит 1 и замкнут по умножению; подгруппа также по обратному.
Пересечение замкнутых объектов замкнуто. Объединение двух подгрупп может не быть группой.
Lean: SetLike создаёт приведение к множеству и ∈; N затем можно использовать как тип.
x : N хранит (x : M) и x.property : (x : M) ∈ N. SetCoe.ext/ Subtype.ext сравнивают значения.
N ≤ P — включение. N ⊓ P — пересечение; N ⊔ P — порождённый объединением объект.
SubmonoidClass позволяет одной лемме работать и с подгруппами. Условия — параметры,
а сам класс свойств имеет тип Prop. Полный Group на подгруппе уже даёт mathlib.

Сначала выполни примеры. Для каждого задания напиши своё прочтение условия,
затем собственную сигнатуру и доказательство/определение. Все условия указаны явно.
Автоматизация разрешена; не подменяй требуемую конструкцию другой с тем же типом.
Файлы независимы: незаконченные задания предыдущего урока не нужны для импорта.
-/

@[ext] structure ClosedMul (M : Type*) [Monoid M] where
  carrier : Set M
  one_mem : 1 ∈ carrier
  mul_mem : ∀ {x y}, x ∈ carrier → y ∈ carrier → x*y ∈ carrier

instance {M : Type*} [Monoid M] : SetLike (ClosedMul M) M where
  coe := ClosedMul.carrier
  coe_injective := by intro S T h; cases S; cases T; cases h; rfl

instance {M : Type*} [Monoid M] (S : ClosedMul M) : Monoid S where
  mul x y := ⟨x*y, S.mul_mem x.property y.property⟩
  one := ⟨1, S.one_mem⟩
  mul_assoc x y z := Subtype.ext (mul_assoc (x : M) y z)
  one_mul x := Subtype.ext (one_mul (x : M))
  mul_one x := Subtype.ext (mul_one (x : M))

#check SetLike.ext
#check Submonoid.mem_inf
#check Subgroup.inv_mem
#check SubmonoidClass

example {M : Type*} [Monoid M] (S : ClosedMul M) (x y : S) :
    ((x*y : S) : M) = (x : M)*(y : M) := rfl
example {G : Type*} [Group G] (H : Subgroup G) (x : H) : x*x⁻¹ = 1 := by simp
example {M : Type*} [Monoid M] (S T : Submonoid M) : S ⊓ T ≤ S := inf_le_left

/- 1. intersection_closed
Дано: {M : Type*} [Monoid M] (S T : ClosedMul M)
Построй объект типа: ClosedMul M
carrier должен быть ровно (S : Set M) ∩ (T : Set M).
-/
-- Моё прочтение:
-- Здесь напиши def intersection_closed с собственной сигнатурой.

/- 2. inf_membership
Дано: {M : Type*} [Monoid M] (S T : Submonoid M) (x : M)
Докажи: x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T

-/
-- Моё прочтение:
-- Здесь напиши theorem inf_membership с собственной сигнатурой.

/- 3. hom_kernel
Дано: {G H : Type*} [Group G] [Group H] (f : G →* H)
Построй объект типа: Subgroup G
Носитель должен быть {x | f x = 1}; заполни one_mem', mul_mem', inv_mem' сам, не используй готовое f.ker.
-/
-- Моё прочтение:
-- Здесь напиши def hom_kernel с собственной сигнатурой.

/- 4. join_contains_both
Дано: {G : Type*} [Group G] (S T : Subgroup G) (x y : G) (hx : x ∈ S) (hy : y ∈ T)
Докажи: x*y ∈ S ⊔ T

-/
-- Моё прочтение:
-- Здесь напиши theorem join_contains_both с собственной сигнатурой.

/- Проверка по памяти. Восстанови три роли N: структура, Set M, Type. Приведи в ℤ × ℤ две подгруппы, объединение которых не замкнуто по сложению. -/

end DrillLean.Hierarchies.Lesson96
