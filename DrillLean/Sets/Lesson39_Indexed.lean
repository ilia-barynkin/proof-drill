import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Sets.Lesson39

variable {α β γ I : Type*}

/-!
Урок 39. Индексированные объединения и пересечения

Цель: работать с семейством A : I → Set α через ∃ и ∀.
Перед началом: №35–38.

⋃ i, A i и ⋂ i, A i — множества элементов α; I задаёт индексы.
mem_iUnion переводит принадлежность в ∃ i, x ∈ A i.
mem_iInter переводит принадлежность в ∀ i, x ∈ A i.
В отличие от бинарного ∩, здесь удобно явно применить .mp/.mpr или simp only.
Область действия i продолжается вправо: ставь скобки вокруг ⋃ и ⋂.
Ввод: ⋃ — \bigcup, ⋂ — \bigcap.
Основной результат — включение между объединениями семейств.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Set.mem_iUnion
#check Set.mem_iInter
#check Set.iUnion_subset
#check Set.iInter_subset

example (A : I → Set α) (i : I) (x : α) (hx : x ∈ A i) :
    x ∈ ⋃ j, A j := by
  exact Set.mem_iUnion.mpr ⟨i, hx⟩

example (A : I → Set α) (x : α) (hx : x ∈ ⋂ i, A i) (j : I) : x ∈ A j := by
  exact Set.mem_iInter.mp hx j

example (A : I → Set α) (s : Set α) (h : ∀ i, A i ⊆ s) : (⋃ i, A i) ⊆ s := by
  exact Set.iUnion_subset h

/- 1. constant_union_witness

Дано:
  (s : Set α) (i₀ : I)
Докажи:
  s ⊆ ⋃ _i : I, s
Почему условие i₀ : I здесь существенно?
-/
-- Моё прочтение:
-- Здесь напиши theorem constant_union_witness с собственными параметрами и доказательством.

/- 2. inter_to_member

Дано:
  (A : I → Set α) (i : I)
Докажи:
  (⋂ j, A j) ⊆ A i
Сначала через принадлежность, затем через опорную лемму.
-/
-- Моё прочтение:
-- Здесь напиши theorem inter_to_member с собственными параметрами и доказательством.

/- 3. union_family_mono

Дано:
  (A B : I → Set α) (h : ∀ i, A i ⊆ B i)
Докажи:
  (⋃ i, A i) ⊆ ⋃ i, B i

-/
-- Моё прочтение:
-- Здесь напиши theorem union_family_mono с собственными параметрами и доказательством.

/- 4. inter_family_pair

Дано:
  (A B : I → Set α)
Докажи:
  (⋂ i, A i ∩ B i) = (⋂ i, A i) ∩ (⋂ i, B i)

-/
-- Моё прочтение:
-- Здесь напиши theorem inter_family_pair с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Восстанови mem_iUnion и mem_iInter с правильными кванторами.
2. Чем отличается iUnion_subset от iInter_subset?
3. Какими будут ⋃ и ⋂ при пустом типе индексов?
-/

end DrillLean.Sets.Lesson39
