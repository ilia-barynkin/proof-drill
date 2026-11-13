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
#check' Set.ext
#check' Set.Subset.antisymm
#check' Set.mem_union
#check' Set.union_subset_iff
#check' Set.union_comm
#check' Set.union_inter_distrib_left

-- ext                          (h : ∀ (x : α), x ∈ a ↔ x ∈ b) : a = b
-- Subset.antisymm              (h₁ : a ⊆ b) (h₂ : b ⊆ a) : a = b
-- mem_union                    (x : α) (a b : Set α) : x ∈ a ∪ b ↔ x ∈ a ∨ x ∈ b
-- union_subset_iff             s ∪ t ⊆ u ↔ s ⊆ u ∧ t ⊆ u
-- union_comm                   (a b : Set α) : a ∪ b = b ∪ a
-- union_inter_distrib_left     s t u : Set α) : s ∪ t ∩ u = (s ∪ t) ∩ (s ∪ u)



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
-- Моё прочтение: Если одно множество является подмножеством другого, то объединение первого множества с третьим является подмножеством объединения второго с третьим.
-- Здесь напиши theorem inter_mono_left с собственными параметрами и доказательством.

theorem inter_mono_left
  (s t u : Set α)
  (h : s ⊆ t) :
  s ∩ u ⊆ t ∩ u := by
  intro x hsu
  obtain ⟨hxs, hxu⟩ := hsu
  have hxt := h hxs
  exact mem_inter hxt hxu


/- 2. union_reorder

Дано:
  (s t : Set α)
Докажи:
  s ∪ t = t ∪ s
Сначала через ext и разбор принадлежности, затем одной опорной леммой.
-/
-- Моё прочтение: Операция объединения множеств одного типа элементов коммутативно
-- Здесь напиши theorem union_reorder с собственными параметрами и доказательством.
theorem union_reorder
  (s t : Set α):
  s ∪ t = t ∪ s := by
  apply ext
  intro x
  constructor
  ·
    intro hxs
    have := (mem_union x s t).mp hxs
    apply (mem_union x t s).mpr
    apply (or_comm).mpr
    exact this

  ·
    intro hxts
    have := (mem_union x t s).mp hxts
    apply (mem_union x s t).mpr
    apply (or_comm).mpr
    exact this

theorem union_reorder_1
  (s t : Set α):
  s ∪ t = t ∪ s := by
    rw [union_comm]

/- 3. subset_iff_inter

Дано:
  (s t : Set α)
Докажи:
  s ⊆ t ↔ s ∩ t = s

-/
-- Моё прочтение: Пересечение двух множеств равно одному из них титт, когда первое множество включено во второе.
-- Здесь напиши theorem subset_iff_inter с собственными параметрами и доказательством.

theorem subset_iff_inter
  (s t : Set α):
  s ⊆ t ↔ s ∩ t = s := by
  rw [Set.ext_iff]
  constructor
  intro hst
  rw[Set.subset_def] at hst
  intro x
  --rw[Set.subset_def] at hst
  specialize hst x
  constructor
  intro h
  obtain ⟨_1, _2⟩ := h
  exact _1
  intro h
  constructor
  exact h
  exact hst h
  intro h
  rw [Set.subset_def]
  intro x
  specialize h x
  intro hxs
  have := h.mpr hxs
  obtain ⟨_1', _2'⟩ := this
  exact _2'


/- 4. union_inter_distrib

Дано:
  (s t u : Set α)
Докажи:
  s ∪ (t ∩ u) = (s ∪ t) ∩ (s ∪ u)
После доказательства по элементам воспроизведи результат вызовом именованной леммы.
-/
-- Моё прочтение: Операция объединения леводистрибутивна относительно пересечения.
-- Здесь напиши theorem union_inter_distrib с собственными параметрами и доказательством.

theorem union_inter_distrib
  (s t u : Set α):
  s ∪ (t ∩ u) = (s ∪ t) ∩ (s ∪ u) := by
  ext x
  simp
  constructor
  rintro (hs | ⟨ht, hu⟩ )
  simp [hs]
  simp [ht, hu]
  rintro ⟨(hs | ht), (hs' | hu)⟩
  simp [hs]
  simp [hs]
  simp [hs']
  simp [ht]
  simp [hu]

theorem union_inter_distrib'
  (s t u : Set α):
  s ∪ (t ∩ u) = (s ∪ t) ∩ (s ∪ u) := by
  apply union_inter_distrib_left

/- Проверка по памяти (закрой опорные имена и примеры).
1. Назови два способа доказать s = t.
    ext, Subset.antisymm
2. Восстанови утверждение union_subset_iff.
    Объединение двух множеств включено в третье титт, когда каждое из этих множеств содержится в третьем.
3. В №3 проверь порядок двух включений.
-/


end DrillLean.Sets.Lesson36
