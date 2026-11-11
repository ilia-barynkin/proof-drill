import Mathlib

set_option autoImplicit false

namespace DrillLean.Hierarchies.Lesson95

/-!
Урок 95. Морфизмы: функция с законами
Источник: Mathematics in Lean, §8.2.
https://leanprover-community.github.io/mathematics_in_lean/C08_Hierarchies.html

Цель: строить морфизмы и применять одну теорему к разным видам морфизмов.
Математика: f(1)=1, f(xy)=f(x)f(y); композиция сохраняет эти законы.
Lean: CoeFun позволяет f x вместо f.toFun x. DFunLike дополнительно требует
инъективности перехода к функции, поэтому равенство морфизмов покомпонентно.
FunLike — случай функции с независимым типом результата. outParam в классе означает:
исходный и целевой типы определяются из типа F; поиск не должен угадывать их заранее.
У функции f может быть предикат Continuous f/Monotone f; у M →* N функция упакована.
Теоремы MonoidHomClass применимы и к M →* N, и к R →+* S (гомоморфизмам колец).
OrderHom (α →o β) упаковывает монотонную функцию. Порядок — отдельное свойство,
оно не следует из сохранения умножения.

Сначала выполни примеры. Для каждого задания напиши своё прочтение условия,
затем собственную сигнатуру и доказательство/определение. Все условия указаны явно.
Автоматизация разрешена; не подменяй требуемую конструкцию другой с тем же типом.
Файлы независимы: незаконченные задания предыдущего урока не нужны для импорта.
-/

@[ext] structure ToyHom (M N : Type*) [Monoid M] [Monoid N] where
  toFun : M → N
  one_law : toFun 1 = 1
  mul_law : ∀ x y, toFun (x*y) = toFun x * toFun y

instance {M N : Type*} [Monoid M] [Monoid N] :
    FunLike (ToyHom M N) M N where
  coe := ToyHom.toFun
  coe_injective := by intro f g h; cases f; cases g; cases h; rfl

instance {M N : Type*} [Monoid M] [Monoid N] :
    MonoidHomClass (ToyHom M N) M N where
  map_one := ToyHom.one_law
  map_mul := ToyHom.mul_law

#check DFunLike.ext
#check map_one
#check map_mul
#check map_inv
#check OrderHom.monotone

example {F M N : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) (x y : M) (h : x*y=1) : f x*f y=1 := by
  rw [← map_mul, h, map_one]
example {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) :
    f (x*1) = f x := by simp
example {α β : Type*} [Preorder α] [Preorder β] (f : α →o β) (x y : α)
    (h : x ≤ y) : f x ≤ f y := f.monotone h

/- 1. identity_hom
Дано: (M : Type*) [Monoid M]
Построй объект типа: ToyHom M M
Функция toFun обязана быть id.
-/
-- Моё прочтение:
-- Здесь напиши def identity_hom с собственной сигнатурой.

/- 2. compose_hom
Дано: {M N P : Type*} [Monoid M] [Monoid N] [Monoid P] (f : ToyHom M N) (g : ToyHom N P)
Построй объект типа: ToyHom M P
Функция toFun обязана быть fun x => g (f x).
-/
-- Моё прочтение:
-- Здесь напиши def compose_hom с собственной сигнатурой.

/- 3. hom_extensionality
Дано: {M N : Type*} [Monoid M] [Monoid N] (f g : ToyHom M N) (h : ∀ x, f x = g x)
Докажи: f = g

-/
-- Моё прочтение:
-- Здесь напиши theorem hom_extensionality с собственной сигнатурой.

/- 4. generic_inverse
Дано: {F G H : Type*} [Group G] [Group H] [FunLike F G H] [MonoidHomClass F G H] (f : F) (x : G)
Докажи: f (x⁻¹) = (f x)⁻¹

-/
-- Моё прочтение:
-- Здесь напиши theorem generic_inverse с собственной сигнатурой.

/- Проверка по памяти. Без файла выпиши тип map_mul со всеми нужными классами. Почему не нужно повторно доказывать его для RingHom? Вспомни №88 порядок f.trans g. -/

end DrillLean.Hierarchies.Lesson95
