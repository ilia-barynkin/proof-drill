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
#check' Set.Nonempty
#check' nonempty_of_mem
#check' Set.mem_singleton_iff
#check' Set.mem_insert_iff
#check' Set.singleton_subset_iff

--Set.Nonempty (s : Set α) : Prop ⊢ {α : Type u} → Set α → Prop
-- nonempty_of_mem (h : x ∈ s) : s.Nonempty
--mem_singleton_iff : a ∈ {b} ↔ a = b
--mem_insert_iff : x ∈ insert a s ↔ x = a ∨ x ∈ s
--singleton_subset_iff : {a} ⊆ s ↔ a ∈ s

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

theorem restrict_forall
  (s t: Set α)
  (P : α -> Prop)
  (hst : s ⊆ t)
  (h : ∀ x ∈ t, P x) :
  ∀ x ∈ s, P x := by
  intro x hs
  have := hst hs
  exact h x this

/- 2. move_witness

Дано:
  (s t : Set α) (P : α → Prop) (hst : s ⊆ t) (h : ∃ x ∈ s, P x)
Докажи:
  ∃ x ∈ t, P x

-/
-- Моё прочтение:
-- Здесь напиши theorem move_witness с собственными параметрами и доказательством.

theorem move_witness
  (s t : Set α)
  (P : α -> Prop)
  (hst : s ⊆ t)
  (h : ∃ x ∈ s, P x) :
  ∃ x ∈ t, P x := by
  obtain ⟨x, ⟨hs, hp⟩ ⟩ := h
  replace hs :=  hst hs
  apply Exists.intro x
  constructor
  exact hs
  exact hp

/- 3. singleton_test

Дано:
  (a : α) (s : Set α)
Докажи:
  ({a} : Set α) ⊆ s ↔ a ∈ s
После доказательства по определению найди короткую запись через опорную лемму.
-/
-- Моё прочтение:
-- Здесь напиши theorem singleton_test с собственными параметрами и доказательством.

  theorem singleton_test
  (a : α)
  (s : Set α) :
  ({a} : Set α) ⊆ s <-> a ∈ s := by
    simp only [singleton_subset_iff]

/- 4. union_has_witness

Дано:
  (s t : Set α)
Докажи:
  (s ∪ t).Nonempty ↔ s.Nonempty ∨ t.Nonempty

-/

  theorem union_has_withess
  (s t : Set α) :
  (s ∪ t).Nonempty ↔ s.Nonempty ∨ t.Nonempty := by
    simp only [union_def]
    constructor
    rintro ⟨x, b⟩
    simp only [mem_ofPred_eq] at b
    obtain (hxs | hxt) := b
    have := nonempty_of_mem hxs
    simp only [this, true_or]
    have := nonempty_of_mem hxt
    simp only [this, or_true]

    intro h
    rw [nonempty_def, nonempty_def] at h
    obtain (l | r) := h
    obtain ⟨x, h⟩ := l
    simp [mem_setOf_eq.mpr] at h







-- Моё прочтение:
-- Здесь напиши theorem union_has_witness с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Сколько аргументов принимает h : ∀ x ∈ s, P x?
2. Сколько частей получится после разбора ∃ x ∈ s, P x?
3. Назови лемму для {a} ⊆ s.
-/

end DrillLean.Sets.Lesson38
