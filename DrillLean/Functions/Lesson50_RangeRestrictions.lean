import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson50

variable {α β γ I : Type*}

/-!
Урок 50. Множество значений и ограничения

Цель: отличать глобальное свойство функции от свойства на выбранном множестве.
Перед началом: №44–48.

range f : Set β состоит из y, для которых ∃ x, f x = y.
У свидетеля range нет отдельного условия x ∈ s.
InjOn f s — ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → f x = f y → x = y.
MapsTo f s u — ∀ ⦃x⦄, x ∈ s → f x ∈ u; это та же проверка, что s ⊆ f ⁻¹' u.
Главный результат — вычисление множества значений композиции.
Для упражнения с модулем: abs_of_nonneg h раскрывает |x| при h : 0 ≤ x.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Set.mem_range
#check Set.range_eq_univ
#check Set.range_comp
#check Set.InjOn
#check Set.MapsTo

example (f : α → β) (x : α) : f x ∈ range f := by
  exact ⟨x, rfl⟩

example (f : α → β) (s : Set α) (u : Set β) (h : MapsTo f s u) : f '' s ⊆ u := by
  exact Set.image_subset_iff.mpr h

example (f : α → β) (hf : Injective f) (s : Set α) : InjOn f s := by
  intro x _ y _ hxy
  exact hf hxy

example (x : ℤ) (hx : 0 ≤ x) : |x| = x := by
  exact abs_of_nonneg hx

/- 1. range_full_iff

Дано:
  (f : α → β)
Докажи:
  range f = univ ↔ Surjective f
После доказательства через свидетелей повтори одной леммой.
-/
-- Моё прочтение:
-- Здесь напиши theorem range_full_iff с собственными параметрами и доказательством.

/- 2. range_composite

Дано:
  (f : α → β) (g : β → γ)
Докажи:
  range (g ∘ f) = g '' range f

-/
-- Моё прочтение:
-- Здесь напиши theorem range_composite с собственными параметрами и доказательством.

/- 3. abs_injective_on_nonnegative

Дано:
  Дополнительных параметров нет.
Докажи:
  InjOn (fun n : ℤ => |n|) {n | 0 ≤ n}

-/
-- Моё прочтение:
-- Здесь напиши theorem abs_injective_on_nonnegative с собственными параметрами и доказательством.

/- 4. restrict_injectivity

Дано:
  (f : α → β) (s t : Set α) (hst : s ⊆ t) (hf : InjOn f t)
Докажи:
  InjOn f s
Повторение направления включения при ограничении универсального свойства.
-/
-- Моё прочтение:
-- Здесь напиши theorem restrict_injectivity с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Чем различаются mem_image и mem_range?
2. Можно ли из InjOn f s получить Injective f без условий на s?
3. Вспомни связь сюръективности и range.
-/

end DrillLean.Functions.Lesson50
