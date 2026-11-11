import Mathlib

set_option autoImplicit false

namespace DrillLean.Hierarchies.Lesson94

/-!
Урок 94. Модули, повторное сложение и согласованность
Источник: Mathematics in Lean, §8.1.
https://leanprover-community.github.io/mathematics_in_lean/C08_Hierarchies.html

Цель: понять поля по умолчанию и причину хранения nsmul внутри AddMonoid.
Математика: модуль — абелева группа M со скалярами из кольца R; векторное пространство
требует поля, модуль — только кольца. n•x есть n повторных сложений.
Lean: уроки 88 и 92. Рекурсия | 0, x => ... | n+1, x => ... задаёт функцию по ℕ.
В [Module R M] обе базовые структуры — параметры; M не восстанавливает неизвестный R.
Если бы получение AddCommGroup M из Module R M требовало поиска неизвестного R,
поиск экземпляров мог бы застрять. SMul R M безопаснее: его цель содержит оба типа.
Одинаковые по теореме функции могут не совпадать по вычислению rfl. Поэтому nsmul
хранят как данные и добавляют законы; родитель получает уже выбранные данные.
Атрибут @[instance_reducible] делает именованную запись удобной для раскрытия
при поиске классов; он сам не регистрирует её как instance.
Две структуры модуля ℤ на ℤ не объявляются здесь конкурирующими экземплярами.

Сначала выполни примеры. Для каждого задания напиши своё прочтение условия,
затем собственную сигнатуру и доказательство/определение. Все условия указаны явно.
Автоматизация разрешена; не подменяй требуемую конструкцию другой с тем же типом.
Файлы независимы: незаконченные задания предыдущего урока не нужны для импорта.
-/

def repeatAdd {A : Type*} [Zero A] [Add A] : ℕ → A → A
  | 0, _ => 0
  | n+1, a => a + repeatAdd n a

class RepeatData (A : Type*) [Zero A] [Add A] where
  times : ℕ → A → A := repeatAdd
  at_zero : ∀ a, times 0 a = 0 := by intro a; rfl
  at_succ : ∀ n a, times (n+1) a = a + times n a := by intros; rfl

@[instance_reducible] def integerRepeat : RepeatData ℤ where
  times n a := (n : ℤ) * a
  at_zero a := by simp
  at_succ n a := by push_cast; ring

#check smul_add
#check add_smul
#check mul_smul
#check nsmul_eq_mul
#check zsmul_eq_mul

example (n : ℕ) (a : ℤ) : integerRepeat.times n a = (n : ℤ)*a := rfl
example {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (r : R) (x y : M) :
    r • (x+y) = r•x + r•y := smul_add r x y
example {R : Type*} [Ring R] (r x : R) : r • x = r*x := rfl

/- 1. repeat_two
Дано: {A : Type*} [AddMonoid A] (a : A)
Докажи: repeatAdd 2 a = a+a

-/
-- Моё прочтение:
-- Здесь напиши theorem repeat_two с собственной сигнатурой.

/- 2. repeat_integer_formula
Дано: (n : ℕ) (a : ℤ)
Докажи: repeatAdd n a = (n : ℤ)*a

-/
-- Моё прочтение:
-- Здесь напиши theorem repeat_integer_formula с собственной сигнатурой.

/- 3. scalar_sum_product
Дано: {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (r s : R) (x y : M)
Докажи: (r*s) • (x+y) = r • (s•x) + r • (s•y)

-/
-- Моё прочтение:
-- Здесь напиши theorem scalar_sum_product с собственной сигнатурой.

/- 4. integer_negative_scalar
Дано: {M : Type*} [AddCommGroup M] (x : M)
Докажи: (-1 : ℤ) • x = -x

-/
-- Моё прочтение:
-- Здесь напиши theorem integer_negative_scalar с собственной сигнатурой.

/- Проверка по памяти. Сравни repeat_integer_formula с примером integerRepeat: где нужна индукция, где rfl? Через 3 дня восстанови ограничения типов у smul_add и mul_smul. -/

end DrillLean.Hierarchies.Lesson94
