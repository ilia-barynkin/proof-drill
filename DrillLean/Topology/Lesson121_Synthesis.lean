import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.Topology.Lesson121

/-!
Урок 121. Синтез: последовательности, компактность и непрерывность
Источник: Mathematics in Lean, 11.1–11.3 review.

Предпосылки: №113–120. Это повторение без новой общей теории.
В произвольной топологии предел последовательности из s лежит в closure s.
Обратное требует дополнительной гипотезы: FirstCountableTopology X
(в каждой точке есть счётный базис окрестностей). Метрические пространства её имеют.
Первая аксиома счётности — не счётность X и не счётность всей топологии.
Сначала восстанови нужные утверждения по памяти, потом открывай Cheatsheet.
Здесь разрешены библиотечные теоремы, чьи доказательства были целью предыдущих уроков.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

#check mem_closure_iff_seq_limit
#check IsClosed.mem_of_tendsto
#check ContinuousAt.tendsto
#check dense_iInter_of_isOpen

example {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {s : Set X} {a : X} :
    a ∈ closure s ↔ ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 a) :=
  mem_closure_iff_seq_limit

example {X : Type*} [MetricSpace X] [CompleteSpace X]
    (U : ℕ → Set X) (ho : ∀ n, IsOpen (U n)) (hd : ∀ n, Dense (U n)) :
    Dense (⋂ n, U n) := dense_iInter_of_isOpen ho hd

/- 1. sequence_in_closure
Дано:
  {X : Type*} [TopologicalSpace X] {u : ℕ → X} {a : X} {s : Set X} (hu : Tendsto u atTop (𝓝 a)) (hs : ∀ n, u n ∈ s)
Докажи:
  a ∈ closure s

-/
-- Моё прочтение:
-- Здесь напиши theorem sequence_in_closure и доказательство.

/- 2. sequence_from_closure
Дано:
  {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {s : Set X} {a : X} (ha : a ∈ closure s)
Докажи:
  ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 a)

-/
-- Моё прочтение:
-- Здесь напиши theorem sequence_from_closure и доказательство.

/- 3. continuous_subsequence
Дано:
  {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] {s : Set X} (hs : IsCompact s) {u : ℕ → X} (hu : ∀ n, u n ∈ s) {f : X → Y} (hf : Continuous f)
Докажи:
  ∃ a ∈ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ u ∘ φ) atTop (𝓝 (f a))

-/
-- Моё прочтение:
-- Здесь напиши theorem continuous_subsequence и доказательство.

/- 4. compact_image_limit
Дано:
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {s : Set X} (hs : IsCompact s) {f : X → Y} (hf : Continuous f) {v : ℕ → Y} {b : Y} (hv : Tendsto v atTop (𝓝 b)) (hvs : ∀ᶠ n in atTop, v n ∈ f '' s)
Докажи:
  ∃ a ∈ s, f a = b
Сравни с №114 eventual_membership_closure: здесь заключение сильнее,
а условие T2Space Y нужно для перехода от компактности к замкнутости.
-/
-- Моё прочтение:
-- Здесь напиши theorem compact_image_limit и доказательство.

/- По памяти: Без подсказок назови точные предпосылки: единственность предела, последовательность к точке замыкания, замкнутость компакта. -/

end DrillLean.Topology.Lesson121
