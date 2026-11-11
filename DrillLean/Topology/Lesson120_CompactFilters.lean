import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.Topology.Lesson120

/-!
Урок 120. Компактность через фильтры и непрерывный образ
Источник: Mathematics in Lean, 11.3 Topological spaces.

Предпосылки: №113–114,118; inf фильтров и образы множеств.
ClusterPt x F означает NeBot (𝓝 x ⊓ F): каждое множество из F встречает
каждую окрестность x. Это слабее Tendsto id F (𝓝 x).
IsCompact s: любой невырожденный фильтр F ≤ 𝓟 s имеет кластерную точку в s.
Для непрерывного образа фильтр на f '' s поднимается на область через
𝓟 s ⊓ comap f F. Равенство push_pull доказывает невырожденность подъёма.
Компактность не требует T2; чтобы получить замкнутость компакта, T2 уже нужно.
Конечное подпокрытие — эквивалентный привычный язык; здесь применяем его API.
Можно использовать предыдущие задания этого урока.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

#check Filter.push_pull
#check Filter.map_principal
#check Filter.NeBot.of_map
#check ClusterPt.map
#check IsCompact.elim_finite_subcover
#check IsCompact.image

example {X : Type*} [TopologicalSpace X] {F : Filter X} {x : X} :
    ClusterPt x F ↔ NeBot (𝓝 x ⊓ F) := Iff.rfl

example {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsCompact s ↔ ∀ (F : Filter X) [NeBot F],
      F ≤ 𝓟 s → ∃ a ∈ s, ClusterPt a F := Iff.rfl

example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {F : Filter X} {G : Filter Y} (hx : ClusterPt x F)
    {f : X → Y} (hc : ContinuousAt f x) (hf : Tendsto f F G) :
    ClusterPt (f x) G := hx.map hc hf

/- 1. compact_cluster
Дано:
  {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s) (F : Filter X) [NeBot F] (hF : F ≤ 𝓟 s)
Докажи:
  ∃ a ∈ s, ClusterPt a F

-/
-- Моё прочтение:
-- Здесь напиши theorem compact_cluster и доказательство.

/- 2. image_push_pull
Дано:
  {X Y : Type*} (f : X → Y) (s : Set X) (F : Filter Y)
Докажи:
  map f (𝓟 s ⊓ comap f F) = 𝓟 (f '' s) ⊓ F

-/
-- Моё прочтение:
-- Здесь напиши theorem image_push_pull и доказательство.

/- 3. compact_image_reconstruction
Дано:
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {s : Set X} (hs : IsCompact s)
Докажи:
  IsCompact (f '' s)
В этом задании раскрой IsCompact и построй поднятый фильтр;
готовая IsCompact.image оставлена для последующего повторения.
-/
-- Моё прочтение:
-- Здесь напиши theorem compact_image_reconstruction и доказательство.

/- 4. finite_subcover
Дано:
  {X ι : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s) (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : s ⊆ ⋃ i, U i)
Докажи:
  ∃ t : Finset ι, s ⊆ ⋃ i ∈ t, U i

-/
-- Моё прочтение:
-- Здесь напиши theorem finite_subcover и доказательство.

/- По памяти: Отличи Tendsto от ClusterPt. Где в доказательстве образа нужна невырожденность? -/

end DrillLean.Topology.Lesson120
