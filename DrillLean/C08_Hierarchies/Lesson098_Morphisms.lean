import Mathlib

set_option autoImplicit false

namespace DrillLean.C08_Hierarchies.Lesson098

/-!
Урок 98. Морфизмы: функция с законами

Цель: упаковать функцию вместе с законами сохранения операций и использовать
общие теоремы для разных типов таких объектов. Предпосылки: структуры и классы.

Гомоморфизм моноидов хранит функцию f : M → N и доказательства f 1 = 1,
f (x*y) = f x*f y. ToyHom ниже задаёт эти данные явно. Чтобы писать f x
для объекта ToyHom, требуется приведение к содержащейся в нём функции.
Класс FunLike предоставляет это приведение и подтверждает его инъективность:
одинаковые функции соответствуют одинаковым объектам данного типа.

DFunLike обобщает ту же идею на функции с типом результата, зависящим
от аргумента. Поэтому его правило ext позволяет сравнивать объекты
равенством значений при каждом входе. Параметры, отмеченные outParam,
позволяют поиску восстанавливать исходный и целевой типы из типа объекта F.

MonoidHomClass отдельно сообщает, что имеющееся приведение сохраняет
единицу и умножение. Общие map_one и map_mul поэтому применяются
и к ToyHom, и к библиотечным морфизмам, у которых есть нужные экземпляры.
Порядковые морфизмы α →o β хранят монотонность: она относится к отношениям
порядка и не выводится автоматически из сохранения умножения.


Источник: Mathematics in Lean. Разбор и рисунки: README.md; опорные леммы: Cheatsheet.md.
В заданиях самостоятельно запиши сигнатуры theorem и доказательства.
-/

-- toFun — функция, one_law и mul_law — доказательства её свойств.
-- Значения x,y берутся из M; равенства результатов сформулированы в N.
@[ext] structure ToyHom (M N : Type*) [Monoid M] [Monoid N] where
  toFun : M → N
  one_law : toFun 1 = 1
  mul_law : ∀ x y, toFun (x*y) = toFun x * toFun y

instance {M N : Type*} [Monoid M] [Monoid N] :
    -- coe выбирает поле toFun. Для coe_injective берутся f,g и равенство
    -- их функций h; разбор записей и h оставляет одинаковые данные.
    -- Поля законов являются доказательствами, поэтому не создают дополнительного
    -- различия между такими записями; заключительное rfl подтверждает равенство.
    FunLike (ToyHom M N) M N where
  coe := ToyHom.toFun
  coe_injective := by intro f g h; cases f; cases g; cases h; rfl

instance {M N : Type*} [Monoid M] [Monoid N] :
    -- Этот экземпляр не меняет функцию. Он делает one_law и mul_law
    -- доступными через общие имена map_one и map_mul.
    MonoidHomClass (ToyHom M N) M N where
  map_one := ToyHom.one_law
  map_mul := ToyHom.mul_law

-- При f,g одного функционального типа и h : ∀ x, f x = g x
-- заключает f = g. Равенство доказывается на каждом аргументе.
#check DFunLike.ext
-- Для объекта с соответствующим классом сохранения единицы доказывает f 1 = 1.
#check map_one
-- Для объекта с классом сохранения умножения даёт f (x*y) = f x*f y.
-- Типы M и N определяют операции внутри аргумента и снаружи функции.
#check map_mul
-- При групповых предпосылках и MonoidHomClass доказывает
-- f (a⁻¹) = (f a)⁻¹. Закон об обратном получается из структуры и уже имеющихся законов.
#check map_inv
-- Для f : α →o β возвращает доказательство Monotone f:
-- если x ≤ y, то f x ≤ f y.
#check OrderHom.monotone

-- Дано f : F с законами моноидного морфизма и h : x*y=1.
-- Цель f x*f y=1 сначала переписывается обратным направлением map_mul
-- в f (x*y)=1. Затем h заменяет аргумент на 1, а map_one даёт f 1=1.
example {F M N : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) (x y : M) (h : x*y=1) : f x*f y=1 := by
  rw [← map_mul, h, map_one]
-- В цели аргумент функции содержит x*1. simp использует закон
-- нейтральности единицы, заменяя этот аргумент на x; обе стороны становятся f x.
-- Здесь достаточно этого упрощения, без явного применения map_mul.
example {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) :
    f (x*1) = f x := by simp
-- Дан порядковый морфизм f и доказательство h : x ≤ y.
-- Поле f.monotone является правилом переноса этого неравенства,
-- поэтому применение f.monotone h имеет тип f x ≤ f y.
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

/- Проверка по памяти. Без файла выпиши тип map_mul со всеми нужными классами. Почему не нужно повторно доказывать его для RingHom? Вспомни №91 порядок f.trans g. -/

end DrillLean.C08_Hierarchies.Lesson098
