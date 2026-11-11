import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.Topology.Lesson118

/-!
Урок 118. Открытые множества, окрестности и индуцированные топологии
Источник: Mathematics in Lean, 11.3 Topological spaces.

Предпосылки: №113–115; прообраз и индексированные операции над множествами.
TopologicalSpace X задаёт семейство открытых множеств: univ, произвольные
объединения и конечные пересечения открыты. Метрика — один способ задать топологию.
s ∈ 𝓝 x означает существование открытого t с x∈t⊆s; само s не обязано быть открыто.
induced f переносит топологию на область, coinduced f — на кодомен.
Порядок топологий в Lean обратен включению открытых множеств:
T ≤ T' означает, что каждое T'-открытое множество T-открыто.
Произвольное пересечение открытых не обязано быть открытым.
TopologicalSpace.mkOfNhds строит топологию из согласованных фильтров окрестностей;
задание nhds_locality проверяет необходимую локальность этих данных.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

#check isOpen_univ
#check isOpen_empty
#check isOpen_iUnion
#check pure_le_nhds
#check eventually_eventually_nhds
#check TopologicalSpace.mkOfNhds
#check TopologicalSpace.nhds_mkOfNhds
#check induced_compose

example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    Continuous f ↔ ∀ s, IsOpen s → IsOpen (f ⁻¹' s) := continuous_def

example {X : Type*} [TopologicalSpace X] {x : X} {s : Set X} :
    s ∈ 𝓝 x ↔ ∃ t, t ⊆ s ∧ IsOpen t ∧ x ∈ t := mem_nhds_iff

example {X Y : Type*} (f : X → Y) (TX : TopologicalSpace X) (TY : TopologicalSpace Y) :
    TopologicalSpace.coinduced f TX ≤ TY ↔ TX ≤ TopologicalSpace.induced f TY :=
  coinduced_le_iff_le_induced

/- 1. finite_open_intersection
Дано:
  {X ι : Type*} [TopologicalSpace X] [Fintype ι] (s : ι → Set X) (hs : ∀ i, IsOpen (s i))
Докажи:
  IsOpen (⋂ i, s i)

-/
-- Моё прочтение:
-- Здесь напиши theorem finite_open_intersection и доказательство.

/- 2. nhds_locality
Дано:
  {α : Type*} (n : α → Filter α) (H₀ : ∀ a, pure a ≤ n a) (H : ∀ a : α, ∀ p : α → Prop, (∀ᶠ x in n a, p x) → ∀ᶠ y in n a, ∀ᶠ x in n y, p x)
Докажи:
  ∀ a, ∀ s ∈ n a, ∃ t ∈ n a, t ⊆ s ∧ ∀ a' ∈ t, s ∈ n a'

-/
-- Моё прочтение:
-- Здесь напиши theorem nhds_locality и доказательство.

/- 3. coinduced_composition
Дано:
  {X Y Z : Type*} (f : X → Y) (g : Y → Z) (TX : TopologicalSpace X) (TZ : TopologicalSpace Z)
Докажи:
  @Continuous Y Z (TopologicalSpace.coinduced f TX) TZ g ↔ @Continuous X Z TX TZ (g ∘ f)

-/
-- Моё прочтение:
-- Здесь напиши theorem coinduced_composition и доказательство.

/- 4. product_topology
Дано:
  (ι : Type*) (X : ι → Type*) (T : ∀ i, TopologicalSpace (X i))
Докажи:
  (Pi.topologicalSpace : TopologicalSpace (∀ i, X i)) = ⨅ i, TopologicalSpace.induced (fun x => x i) (T i)
Короткое доказательство допустимо; словами объясни, почему используется inf,
а не sup, с учётом обратного порядка топологий.
-/
-- Моё прочтение:
-- Здесь напиши theorem product_topology и доказательство.

/- По памяти: Выпиши отличие открытого множества от окрестности. Какая топология тоньше при T ≤ T'? -/

end DrillLean.Topology.Lesson118
