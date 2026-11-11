import Mathlib

set_option autoImplicit false

namespace DrillLean.Logic.Lesson66

/-!
Урок 66. Построение и извлечение свидетеля

Цель: Переносить существование границ, представлений и прообразов.
Перед началом: Lessons64–65; ∃, функции и полиномиальные тождества.
Источник: Mathematics in Lean, 3.2 The Existential Quantifier.

`use a` выбирает свидетель. `rcases h with ⟨a, ha⟩` открывает существование.
`obtain ⟨a, ha⟩ := h` делает то же; `rintro ⟨a, ha⟩` совмещает intro и разбор.
`⟨a, ha⟩` годится и как готовый терм. Существование не даёт заранее выбранного свидетеля.
`Function.Surjective f := ∀ y, ∃ x, f x = y`. `field_simp [hc]` очищает знаменатели при hc : c ≠ 0.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/

def TwoSquares {R : Type*} [CommRing R] (x : R) : Prop := ∃ a b, x = a^2+b^2

#check Exists.intro
#check Function.Surjective
#check dvd_add

example (a : ℝ) : ∃ x : ℝ, a < x ∧ x < a+4 := by
  use a+2
  constructor <;> linarith
example (f : ℝ → ℝ) (h : Function.Surjective f) : ∃ x, f x = 11 := by
  obtain ⟨x, hx⟩ := h 11
  exact ⟨x, hx⟩

/- 1. lower_bound_sum
Дано:
  (f g : ℝ → ℝ) (hf : ∃ A, ∀ x, A ≤ f x) (hg : ∃ B, ∀ x, B ≤ g x)
Докажи:
  ∃ C, ∀ x, C ≤ f x+g x

-/
-- Моё прочтение:
-- Здесь напиши theorem lower_bound_sum со своими параметрами и доказательством.

/- 2. two_squares_product
Дано:
  {R : Type*} [CommRing R] (x y : R) (hx : TwoSquares x) (hy : TwoSquares y)
Докажи:
  TwoSquares (x*y)
Математическая подготовка: самостоятельно проверь тождество (a²+b²)(c²+d²)=(ac−bd)²+(ad+bc)².
-/
-- Моё прочтение:
-- Здесь напиши theorem two_squares_product со своими параметрами и доказательством.

/- 3. surjective_affine
Дано:
  (c d : ℝ) (hc : c ≠ 0)
Докажи:
  Function.Surjective (fun x : ℝ => c*x+d)

-/
-- Моё прочтение:
-- Здесь напиши theorem surjective_affine со своими параметрами и доказательством.

/- 4. surjective_composition
Дано:
  {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Surjective f) (hg : Function.Surjective g)
Докажи:
  Function.Surjective (fun x => g (f x))

-/
-- Моё прочтение:
-- Здесь напиши theorem surjective_composition со своими параметрами и доказательством.

/- Проверка по памяти.
Каков порядок выбора свидетелей в surjective_composition?
Через день запиши по памяти Lesson65.injective_affine и сравни предпосылки.
-/

end DrillLean.Logic.Lesson66
