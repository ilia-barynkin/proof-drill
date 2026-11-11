import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson47

variable {α β γ I : Type*}

/-!
Урок 47. Образ и свидетели

Цель: строить и разбирать принадлежность образу, сохраняя направление равенства.
Перед началом: №46 и Sets №36, 38.

Для s : Set α образ f '' s имеет тип Set β; нужны два апострофа.
y ∈ f '' s означает ∃ x, x ∈ s ∧ f x = y.
Компоненты: прообраз x, принадлежность hx и равенство hxy.
rcases h with ⟨x, hx, rfl⟩ сразу заменяет y на f x.
Основной результат — образ объединения и образ композиции.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Set.mem_image
#check Set.mem_image_of_mem
#check Set.image_mono
#check Set.image_union
#check Set.image_comp

example (f : α → β) (s : Set α) (x : α) (hx : x ∈ s) : f x ∈ f '' s := by
  exact ⟨x, hx, rfl⟩

example (f : α → β) (s : Set α) (x : α) (hx : x ∈ s) : f x ∈ f '' s := by
  exact Set.mem_image_of_mem f hx

example (f : α → β) (s t : Set α) (h : s ⊆ t) : f '' s ⊆ f '' t := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

/- 1. image_of_singleton

Дано:
  (f : α → β) (a : α)
Докажи:
  f '' {a} = {f a}
Повторение singleton и равенства множеств.
-/
-- Моё прочтение:
-- Здесь напиши theorem image_of_singleton с собственными параметрами и доказательством.

/- 2. image_of_union

Дано:
  (f : α → β) (s t : Set α)
Докажи:
  f '' (s ∪ t) = (f '' s) ∪ (f '' t)
Сначала через свидетелей и ext, затем через одну лемму.
-/
-- Моё прочтение:
-- Здесь напиши theorem image_of_union с собственными параметрами и доказательством.

/- 3. image_composite

Дано:
  (f : α → β) (g : β → γ) (s : Set α)
Докажи:
  (g ∘ f) '' s = g '' (f '' s)
Сравни порядок с прообразом композиции из №46.
-/
-- Моё прочтение:
-- Здесь напиши theorem image_composite с собственными параметрами и доказательством.

/- 4. image_nonempty_iff

Дано:
  (f : α → β) (s : Set α)
Докажи:
  (f '' s).Nonempty ↔ s.Nonempty

-/
-- Моё прочтение:
-- Здесь напиши theorem image_nonempty_iff с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. В какую сторону направлено равенство в mem_image?
2. Воспроизведи mem_image_of_mem и image_mono.
3. Что делает rfl внутри шаблона rcases?
-/

end DrillLean.Functions.Lesson47
