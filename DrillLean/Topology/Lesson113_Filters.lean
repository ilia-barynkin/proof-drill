import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.Topology.Lesson113

/-!
Урок 113. Фильтр: большие множества и eventually
Источник: Mathematics in Lean, 11.1 Filters.

Предпосылки: принадлежность, включение, пересечение, кванторы; прочти
№35–39 при необходимости — их решение не предполагается.
Фильтр F : Filter α — семейство «достаточно больших» множеств: univ велико,
надмножество большого велико, пересечение двух больших велико.
Запись ∀ᶠ x in F, P x означает {x | P x} ∈ F.
Для atTop на ℕ это «начиная с некоторого номера». Для 𝓟 s это «на всём s».
У фильтров обратный порядок: F ≤ G означает G.sets ⊆ F.sets.
Пустое множество может принадлежать вырожденному фильтру ⊥;
NeBot F исключает этот случай. «Eventually» без NeBot не даёт свидетеля.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

#check Filter.mem_principal
#check Filter.Eventually.mono
#check Filter.Eventually.of_forall
#check Filter.eventually_atTop

def principalCopy {α : Type*} (s : Set α) : Filter α where
  sets := {t | s ⊆ t}
  univ_sets := subset_univ s
  sets_of_superset := fun hU hUV => hU.trans hUV
  inter_sets := fun hU hV => subset_inter hU hV

example {α : Type*} (s t : Set α) : t ∈ principalCopy s ↔ s ⊆ t := Iff.rfl

example {α : Type*} {F : Filter α} {P Q : α → Prop}
    (hP : ∀ᶠ x in F, P x) (hQ : ∀ᶠ x in F, Q x) :
    ∀ᶠ x in F, P x ∧ Q x := hP.and hQ

/- 1. principal_order
Дано:
  {α : Type*} (s t : Set α)
Докажи:
  𝓟 s ≤ 𝓟 t ↔ s ⊆ t

-/
-- Моё прочтение:
-- Здесь напиши theorem principal_order и доказательство.

/- 2. tail_intersection
Дано:
  (s t : Set ℕ) (hs : ∃ N, ∀ n ≥ N, n ∈ s) (ht : ∃ N, ∀ n ≥ N, n ∈ t)
Докажи:
  ∃ N, ∀ n ≥ N, n ∈ s ∩ t

-/
-- Моё прочтение:
-- Здесь напиши theorem tail_intersection и доказательство.

/- 3. eventual_modus_ponens
Дано:
  {α : Type*} {F : Filter α} {P Q : α → Prop} (hP : ∀ᶠ x in F, P x) (hPQ : ∀ᶠ x in F, P x → Q x)
Докажи:
  ∀ᶠ x in F, Q x

-/
-- Моё прочтение:
-- Здесь напиши theorem eventual_modus_ponens и доказательство.

/- 4. build_tail_filter
Дано:
  (нет дополнительных параметров)
Докажи:
  ∃ F : Filter ℕ, ∀ s : Set ℕ, s ∈ F ↔ ∃ N, ∀ n ≥ N, n ∈ s
Построй Filter ℕ через поля структуры, используя tail_intersection;
временная проверка также проверяет этот структурный вариант.
-/
-- Моё прочтение:
-- Здесь напиши theorem build_tail_filter и доказательство.

/- По памяти: Раскрой eventually для principal и atTop. Почему в пересечении берётся max? -/

end DrillLean.Topology.Lesson113
