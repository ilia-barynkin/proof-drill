import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Sets.Lesson41

variable {α β γ I : Type*}

/-!
Урок 41. Множества множеств

Цель: переходить между Set (Set α) и объединениями/пересечениями.
Перед началом: №38–40.

Для C : Set (Set α) элемент C сам имеет тип Set α.
x ∈ ⋃₀ C означает ∃ s ∈ C, x ∈ s.
x ∈ ⋂₀ C означает ∀ s ∈ C, x ∈ s.
⋃₀ / ⋂₀ набираются через \sUnion / \sInter.
В выражениях s ∈ C и x ∈ s объекты слева имеют разные типы.
Основной результат — раскрытие объединения после добавления множества в C.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Set.mem_sUnion
#check Set.mem_sInter
#check Set.sUnion_eq_biUnion
#check Set.sInter_eq_biInter

example (C : Set (Set α)) (s : Set α) (hs : s ∈ C) : s ⊆ ⋃₀ C := by
  intro x hx
  exact Set.mem_sUnion.mpr ⟨s, hs, hx⟩

example (C : Set (Set α)) (s : Set α) (hs : s ∈ C) : ⋂₀ C ⊆ s := by
  intro x hx
  exact Set.mem_sInter.mp hx s hs

/- 1. union_collection_mono

Дано:
  (C D : Set (Set α)) (h : C ⊆ D)
Докажи:
  ⋃₀ C ⊆ ⋃₀ D
Повторение переноса свидетеля.
-/
-- Моё прочтение:
-- Здесь напиши theorem union_collection_mono с собственными параметрами и доказательством.

/- 2. inter_collection_antitone

Дано:
  (C D : Set (Set α)) (h : C ⊆ D)
Докажи:
  ⋂₀ D ⊆ ⋂₀ C

-/
-- Моё прочтение:
-- Здесь напиши theorem inter_collection_antitone с собственными параметрами и доказательством.

/- 3. union_as_bounded

Дано:
  (C : Set (Set α))
Докажи:
  ⋃₀ C = ⋃ s ∈ C, s
Докажи по принадлежности, затем воспроизведи через библиотечную лемму.
-/
-- Моё прочтение:
-- Здесь напиши theorem union_as_bounded с собственными параметрами и доказательством.

/- 4. union_insert_collection

Дано:
  (C : Set (Set α)) (s : Set α)
Докажи:
  ⋃₀ (insert s C) = s ∪ ⋃₀ C

-/
-- Моё прочтение:
-- Здесь напиши theorem union_insert_collection с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Напиши типы C, s и x.
2. Чем mem_sUnion отличается от mem_iUnion?
3. Как называется связь ⋃₀ с ограниченным ⋃?
-/

end DrillLean.Sets.Lesson41
