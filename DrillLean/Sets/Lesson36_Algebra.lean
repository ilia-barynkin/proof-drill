import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Sets.Lesson36

variable {α β γ I : Type*}

/-!
Урок 36. Равенство множеств и операции

Цель: доказывать равенства через элементы и через два включения.
Перед началом: №35.

x ∈ s ∩ t сводится к x ∈ s ∧ x ∈ t, а x ∈ s ∪ t — к дизъюнкции.
ext x превращает s = t в x ∈ s ↔ x ∈ t.
apply Set.Subset.antisymm создаёт две цели: s ⊆ t и t ⊆ s.
rcases h with ⟨hs, ht⟩ разбирает пару; rcases h with hs | ht создаёт случаи.
rintro x ⟨hs, ht⟩ объединяет intro и rcases. Его использование необязательно.
В x ∈ (∅ : Set α) содержится False; принадлежность univ — True.
Результат урока — взаимосвязь включения, пересечения и объединения.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Set.ext
#check Set.Subset.antisymm
#check Set.mem_union
#check Set.union_subset_iff
#check Set.union_comm
#check Set.union_inter_distrib_left

-- Один факт, два способа организации доказательства.
example (s : Set α) : s ∩ s = s := by
  ext x
  constructor
  · intro hx
    exact hx.1
  · intro hx
    exact ⟨hx, hx⟩

example (s : Set α) : s ∩ s = s := by
  apply Set.Subset.antisymm
  · intro x hx
    exact hx.1
  · intro x hx
    exact ⟨hx, hx⟩

-- .mpr идёт от правой стороны ↔ к левой.
example (s t u : Set α) (hs : s ⊆ u) (ht : t ⊆ u) : s ∪ t ⊆ u := by
  exact Set.union_subset_iff.mpr ⟨hs, ht⟩

/- 1. inter_mono_left

Дано:
  (s t u : Set α) (h : s ⊆ t)
Докажи:
  s ∩ u ⊆ t ∩ u
Повторение №35.
-/
-- Моё прочтение:
-- Здесь напиши theorem inter_mono_left с собственными параметрами и доказательством.

/- 2. union_reorder

Дано:
  (s t : Set α)
Докажи:
  s ∪ t = t ∪ s
Сначала через ext и разбор принадлежности, затем одной опорной леммой.
-/
-- Моё прочтение:
-- Здесь напиши theorem union_reorder с собственными параметрами и доказательством.

/- 3. subset_iff_inter

Дано:
  (s t : Set α)
Докажи:
  s ⊆ t ↔ s ∩ t = s

-/
-- Моё прочтение:
-- Здесь напиши theorem subset_iff_inter с собственными параметрами и доказательством.

/- 4. union_inter_distrib

Дано:
  (s t u : Set α)
Докажи:
  s ∪ (t ∩ u) = (s ∪ t) ∩ (s ∪ u)
После доказательства по элементам воспроизведи результат вызовом именованной леммы.
-/
-- Моё прочтение:
-- Здесь напиши theorem union_inter_distrib с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Назови два способа доказать s = t.
2. Восстанови утверждение union_subset_iff.
3. В №3 проверь порядок двух включений.
-/

end DrillLean.Sets.Lesson36
