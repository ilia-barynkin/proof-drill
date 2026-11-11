import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson48

variable {α β γ I : Type*}

/-!
Урок 48. Связь образа и прообраза

Цель: помнить безусловные включения и условия превращения их в равенства.
Перед началом: №44–47.

image_subset_iff связывает f '' s ⊆ u и s ⊆ f ⁻¹' u.
Это способ заменить разбор свидетелей проверкой значения f x.
Всегда s ⊆ f ⁻¹' (f '' s) и f '' (f ⁻¹' u) ⊆ u.
Для первого равенства достаточно Injective f, для второго — Surjective f.
Основной результат — оба равенства с явно указанными условиями.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Set.image_subset_iff
#check Set.subset_preimage_image
#check Set.image_preimage_subset
#check Set.preimage_image_eq
#check Set.image_preimage_eq

example (f : α → β) (s : Set α) (u : Set β) (h : s ⊆ f ⁻¹' u) : f '' s ⊆ u := by
  exact Set.image_subset_iff.mpr h

example (f : α → β) (s : Set α) : s ⊆ f ⁻¹' (f '' s) := by
  intro x hx
  exact ⟨x, hx, rfl⟩

example (f : α → β) (u : Set β) : f '' (f ⁻¹' u) ⊆ u := by
  rintro y ⟨x, hx, rfl⟩
  exact hx

/- 1. image_bound_equivalence

Дано:
  (f : α → β) (s : Set α) (u : Set β)
Докажи:
  f '' s ⊆ u ↔ s ⊆ f ⁻¹' u
В этом задании докажи обе стороны по определениям, затем сравни с леммой.
-/
-- Моё прочтение:
-- Здесь напиши theorem image_bound_equivalence с собственными параметрами и доказательством.

/- 2. recover_source

Дано:
  (f : α → β) (hf : Injective f) (s : Set α)
Докажи:
  f ⁻¹' (f '' s) = s
Напиши доказательство через два включения и ещё одно — через опорное имя.
-/
-- Моё прочтение:
-- Здесь напиши theorem recover_source с собственными параметрами и доказательством.

/- 3. recover_target

Дано:
  (f : α → β) (hf : Surjective f) (u : Set β)
Докажи:
  f '' (f ⁻¹' u) = u

-/
-- Моё прочтение:
-- Здесь напиши theorem recover_target с собственными параметрами и доказательством.

/- 4. pull_bound_back

Дано:
  (f : α → β) (s t : Set α) (hf : Injective f) (h : f '' s ⊆ f '' t)
Докажи:
  s ⊆ t
Применение: используй уже доказанные результаты или их библиотечные аналоги.
-/
-- Моё прочтение:
-- Здесь напиши theorem pull_bound_back с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. По памяти допиши условия двух равенств.
2. В какую сторону применять image_subset_iff при цели f '' s ⊆ u?
3. Вернись к №44.1 и №46.3 и повтори без старого текста.
-/

end DrillLean.Functions.Lesson48
