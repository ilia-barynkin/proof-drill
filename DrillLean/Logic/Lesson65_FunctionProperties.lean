import Mathlib

set_option autoImplicit false

namespace DrillLean.Logic.Lesson65

/-!
Урок 65. Свойства функций под кванторами

Цель: Переносить монотонность, симметрию и инъективность через операции.
Перед началом: Lesson64; композиция, чётность и нечётность функций.
Источник: Mathematics in Lean, 3.1 Implication and the Universal Quantifier.

`Monotone f` раскрывается в `∀ ⦃a b⦄, a ≤ b → f a ≤ f b`.
`Function.Injective f` превращает равенство значений в равенство аргументов.
Здесь `EvenFn f := ∀ x, f (-x) = f x`, `OddFn f := ∀ x, f (-x) = -f x`.
Это явное соглашение об ориентации равенства; в книге встречается обратная ориентация.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/

def EvenFn (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = f x
def OddFn (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = -f x

#check Monotone
#check Monotone.comp
#check Function.Injective
#check mul_left_cancel₀

example (f g : ℝ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    Monotone (fun x => f x + g x) := by
  intro a b hab
  exact add_le_add (hf hab) (hg hab)
example (f g : ℝ → ℝ) (hf : EvenFn f) (hg : EvenFn g) : EvenFn (fun x => f x+g x) := by
  intro x
  change f (-x) + g (-x) = f x + g x
  rw [hf x, hg x]

/- 1. monotone_composition
Дано:
  (f g : ℝ → ℝ) (hf : Monotone f) (hg : Monotone g)
Докажи:
  Monotone (fun x => f (g x))

-/
-- Моё прочтение:
-- Здесь напиши theorem monotone_composition со своими параметрами и доказательством.

/- 2. monotone_scale
Дано:
  (f : ℝ → ℝ) (c : ℝ) (hf : Monotone f) (hc : 0 ≤ c)
Докажи:
  Monotone (fun x => c*f x)

-/
-- Моё прочтение:
-- Здесь напиши theorem monotone_scale со своими параметрами и доказательством.

/- 3. odd_times_odd
Дано:
  (f g : ℝ → ℝ) (hf : OddFn f) (hg : OddFn g)
Докажи:
  EvenFn (fun x => f x*g x)

-/
-- Моё прочтение:
-- Здесь напиши theorem odd_times_odd со своими параметрами и доказательством.

/- 4. injective_affine
Дано:
  (c d : ℝ) (hc : c ≠ 0)
Докажи:
  Function.Injective (fun x : ℝ => c*x+d)
Итог: объясни отдельно роль c ≠ 0 и почему произвольный сдвиг d допустим.
-/
-- Моё прочтение:
-- Здесь напиши theorem injective_affine со своими параметрами и доказательством.

/- Проверка по памяти.
Восстанови порядок аргументов Monotone. Почему постоянная функция монотонна, но обычно не инъективна?
Через три дня повтори Lesson64.bounded_product.
-/

end DrillLean.Logic.Lesson65
