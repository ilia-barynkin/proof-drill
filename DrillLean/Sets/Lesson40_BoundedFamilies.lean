import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Sets.Lesson40

variable {α β γ I : Type*}

/-!
Урок 40. Семейства с ограничением на индекс

Цель: учитывать отдельно индекс и доказательство его принадлежности.
Перед началом: №38–39.

При A : I → Set α и r : Set I запись ⋃ i ∈ r, A i имеет два связывания.
Принадлежность разворачивается в ∃ i, i ∈ r ∧ x ∈ A i.
Для ⋂ i ∈ r, A i получается ∀ i, i ∈ r → x ∈ A i.
Новые имена mem_iUnion₂ и mem_iInter₂ упаковывают сразу оба шага.
Результат урока — поведение семейства при изменении множества индексов.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Set.mem_iUnion₂
#check Set.mem_iInter₂
#check Set.mem_iUnion
#check Set.mem_iInter

example (A : I → Set α) (r : Set I) (i : I) (hi : i ∈ r)
    (x : α) (hx : x ∈ A i) : x ∈ ⋃ j ∈ r, A j := by
  exact Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩

example (A : I → Set α) (r : Set I) (x : α)
    (hx : x ∈ ⋂ i ∈ r, A i) (j : I) (hj : j ∈ r) : x ∈ A j := by
  exact Set.mem_iInter₂.mp hx j hj

/- 1. bounded_union_mono

Дано:
  (A : I → Set α) (r q : Set I) (h : r ⊆ q)
Докажи:
  (⋃ i ∈ r, A i) ⊆ ⋃ i ∈ q, A i

-/
-- Моё прочтение:
-- Здесь напиши theorem bounded_union_mono с собственными параметрами и доказательством.

/- 2. bounded_inter_antitone

Дано:
  (A : I → Set α) (r q : Set I) (h : r ⊆ q)
Докажи:
  (⋂ i ∈ q, A i) ⊆ ⋂ i ∈ r, A i

-/
-- Моё прочтение:
-- Здесь напиши theorem bounded_inter_antitone с собственными параметрами и доказательством.

/- 3. no_indices

Дано:
  (A : I → Set α)
Докажи:
  (⋃ i ∈ (∅ : Set I), A i) = ∅
Повторение смысла ∅ и существования.
-/
-- Моё прочтение:
-- Здесь напиши theorem no_indices с собственными параметрами и доказательством.

/- 4. split_index_set

Дано:
  (A : I → Set α) (r q : Set I)
Докажи:
  (⋃ i ∈ r ∪ q, A i) = (⋃ i ∈ r, A i) ∪ (⋃ i ∈ q, A i)

-/
-- Моё прочтение:
-- Здесь напиши theorem split_index_set с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Сколько компонент у свидетеля mem_iUnion₂?
2. При расширении r что происходит с ⋃ i ∈ r и с ⋂ i ∈ r?
3. Проговори различие типов r и A.
-/

end DrillLean.Sets.Lesson40
