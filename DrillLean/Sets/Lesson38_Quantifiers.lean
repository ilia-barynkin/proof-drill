import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Sets.Lesson38

variable {α β γ I : Type*}

/-!
Урок 38. Кванторы по множеству и непустота

Цель: переносить свойства и свидетелей вдоль включений.
Перед началом: №35–37.

∀ x ∈ s, P x — это ∀ x, x ∈ s → P x.
∃ x ∈ s, P x — это ∃ x, x ∈ s ∧ P x.
s.Nonempty — это ∃ x, x ∈ s. Для свидетельства подходит ⟨x, hx⟩.
{a} : Set α — одноэлементное множество; insert a s добавляет a к s.
Не путай {a} с {x | P x}: внутри фигурных скобок разная грамматика.
Основной результат — критерий непустоты объединения.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Set.Nonempty
#check Set.mem_singleton_iff
#check Set.mem_insert_iff
#check Set.singleton_subset_iff

example (s : Set α) (P Q : α → Prop)
    (h : ∀ x ∈ s, P x ∧ Q x) : ∀ x ∈ s, Q x := by
  intro x hx
  exact (h x hx).2

example (s : Set α) (P : α → Prop) (h : ∃ x ∈ s, P x) : s.Nonempty := by
  rcases h with ⟨x, hx, _⟩
  exact ⟨x, hx⟩

example (a : α) : a ∈ ({a} : Set α) := by
  exact Set.mem_singleton_iff.mpr rfl

/- 1. restrict_forall

Дано:
  (s t : Set α) (P : α → Prop) (hst : s ⊆ t) (h : ∀ x ∈ t, P x)
Докажи:
  ∀ x ∈ s, P x
Повторение применения включения.
-/
-- Моё прочтение:
-- Здесь напиши theorem restrict_forall с собственными параметрами и доказательством.

/- 2. move_witness

Дано:
  (s t : Set α) (P : α → Prop) (hst : s ⊆ t) (h : ∃ x ∈ s, P x)
Докажи:
  ∃ x ∈ t, P x

-/
-- Моё прочтение:
-- Здесь напиши theorem move_witness с собственными параметрами и доказательством.

/- 3. singleton_test

Дано:
  (a : α) (s : Set α)
Докажи:
  ({a} : Set α) ⊆ s ↔ a ∈ s
После доказательства по определению найди короткую запись через опорную лемму.
-/
-- Моё прочтение:
-- Здесь напиши theorem singleton_test с собственными параметрами и доказательством.

/- 4. union_has_witness

Дано:
  (s t : Set α)
Докажи:
  (s ∪ t).Nonempty ↔ s.Nonempty ∨ t.Nonempty

-/
-- Моё прочтение:
-- Здесь напиши theorem union_has_witness с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Сколько аргументов принимает h : ∀ x ∈ s, P x?
2. Сколько частей получится после разбора ∃ x ∈ s, P x?
3. Назови лемму для {a} ⊆ s.
-/

end DrillLean.Sets.Lesson38
