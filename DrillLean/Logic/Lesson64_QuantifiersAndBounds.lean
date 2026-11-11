import Mathlib

set_option autoImplicit false

namespace DrillLean.Logic.Lesson64

/-!
Урок 64. Кванторы и равномерные границы

Цель: Понять зависимость переменных и переносить поточечные оценки.
Перед началом: Basics; чтение f x и неравенств.
Источник: Mathematics in Lean, 3.1 Implication and the Universal Quantifier.

`intro x hx` раскрывает `∀ x, P x → Q x`. `(h x)` специализирует ∀.
`Upper f A` — одна граница A для всех x; она не зависит от x.
`change` заменяет цель определительно равной; `dsimp` раскрывает применения `fun`.
`(x : ℝ)` — явный аргумент; `{x : ℝ}` — неявный. Оба остаются частью утверждения.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/

def Upper (f : ℝ → ℝ) (A : ℝ) : Prop := ∀ x, f x ≤ A
def Lower (f : ℝ → ℝ) (A : ℝ) : Prop := ∀ x, A ≤ f x

#check add_le_add
#check mul_nonneg
#check mul_le_mul_of_nonneg_left
#check Set.Subset

example (f : ℝ → ℝ) (A B : ℝ) (h : Upper f A) (hAB : A ≤ B) : Upper f B := by
  intro x
  exact le_trans (h x) hAB
example (f g : ℝ → ℝ) (A B : ℝ) (hf : Upper f A) (hg : Upper g B) :
    Upper (fun x => f x + g x) (A+B) := by
  intro x
  exact add_le_add (hf x) (hg x)

/- 1. lower_sum
Дано:
  (f g : ℝ → ℝ) (A B : ℝ) (hf : Lower f A) (hg : Lower g B)
Докажи:
  Lower (fun x => f x+g x) (A+B)

-/
-- Моё прочтение:
-- Здесь напиши theorem lower_sum со своими параметрами и доказательством.

/- 2. positive_product
Дано:
  (f g : ℝ → ℝ) (hf : Lower f 0) (hg : Lower g 0)
Докажи:
  Lower (fun x => f x*g x) 0

-/
-- Моё прочтение:
-- Здесь напиши theorem positive_product со своими параметрами и доказательством.

/- 3. bounded_product
Дано:
  (f g : ℝ → ℝ) (A B : ℝ) (hf : Upper f A) (hg : Upper g B) (hg0 : Lower g 0) (hA : 0 ≤ A)
Докажи:
  Upper (fun x => f x*g x) (A*B)

-/
-- Моё прочтение:
-- Здесь напиши theorem bounded_product со своими параметрами и доказательством.

/- 4. subset_transitivity
Дано:
  {α : Type*} (r s t : Set α) (hrs : r ⊆ s) (hst : s ⊆ t)
Докажи:
  r ⊆ t

-/
-- Моё прочтение:
-- Здесь напиши theorem subset_transitivity со своими параметрами и доказательством.

/- Проверка по памяти.
Сравни `∃ A, ∀ x, f x ≤ A` и `∀ x, ∃ A, f x ≤ A`.
По памяти восстанови Lesson59.mixed_chain.
-/

end DrillLean.Logic.Lesson64
