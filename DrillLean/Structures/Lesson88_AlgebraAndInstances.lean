import Mathlib

set_option autoImplicit false

namespace DrillLean.Structures.Lesson88

/-!
Урок 88. Операции, аксиомы и поиск экземпляров
Источник: Mathematics in Lean, §7.2.
https://leanprover-community.github.io/mathematics_in_lean/C07_Structures.html

Цель: различать носитель, структуру на нём и экземпляр класса.
Математика: моноид — ассоциативная операция с нейтральным элементом;
группа добавляет обратные. Перестановка — биекция типа в себя.
Lean: уроки 86–87. (s : Laws α) передаётся явно; [C α] ищется через instance;
{α : Type*} восстанавливается из аргументов. class — структура с поиском экземпляров.
Add α назначает только +, без аксиом. Inhabited α хранит default, а не единственность.
Equiv α β (α ≃ β) хранит функцию, обратную и два закона. f.trans g означает g ∘ f.
Умножение перестановок ориентировано иначе: (f * g) x = f (g x).
Не ставь второй глобальный Group на существующий тип: новая операция может конфликтовать.

Сначала выполни примеры. Для каждого задания напиши своё прочтение условия,
затем собственную сигнатуру и доказательство/определение. Все условия указаны явно.
Автоматизация разрешена; не подменяй требуемую конструкцию другой с тем же типом.
Файлы независимы: незаконченные задания предыдущего урока не нужны для импорта.
-/

structure AddLaws (α : Type*) where
  add : α → α → α
  zero : α
  neg : α → α
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add : ∀ a, add (neg a) a = zero

structure BundledAdd where
  carrier : Type
  laws : AddLaws carrier

@[ext] structure Counter where
  value : ℤ

instance : Add Counter := ⟨fun a b => ⟨a.value + b.value⟩⟩
instance : Inhabited Counter := ⟨⟨0⟩⟩

class Twice (α : Type*) where
  twice : α → α
instance : Twice Counter := ⟨fun a => a + a⟩

#check AddLaws.assoc
#check Twice.twice
#check Equiv.symm_apply_apply
#check Equiv.apply_symm_apply

example (a b : Counter) : (a + b).value = a.value + b.value := rfl
example : ([] : List Counter).headI = default := rfl
example {α β γ : Type*} (f : α ≃ β) (g : β ≃ γ) (x : α) :
    (f.trans g) x = g (f x) := rfl

/- 1. integer_add_laws
Дано: дополнительных параметров нет.
Построй объект типа: AddLaws ℤ
Операции обязаны быть обычными сложением, нулём и отрицанием целых.
-/
-- Моё прочтение:
-- Здесь напиши def integer_add_laws с собственной сигнатурой.

/- 2. twice_value
Дано: (a : Counter)
Докажи: (Twice.twice a).value = 2 * a.value

-/
-- Моё прочтение:
-- Здесь напиши theorem twice_value с собственной сигнатурой.

/- 3. perm_multiplication_order
Дано: {α : Type*} (f g : Equiv.Perm α) (x : α)
Докажи: (f * g) x = f (g x)

-/
-- Моё прочтение:
-- Здесь напиши theorem perm_multiplication_order с собственной сигнатурой.

/- 4. perm_cancel
Дано: {α : Type*} (f g : Equiv.Perm α)
Докажи: f * g * g⁻¹ = f

-/
-- Моё прочтение:
-- Здесь напиши theorem perm_cancel с собственной сигнатурой.

/- Проверка по памяти. Восстанови три вида скобок параметров. Назови отдельно данные и аксиомы AddLaws. Повтори №86 scale_composes на носителе ℤ × ℤ. -/

end DrillLean.Structures.Lesson88
