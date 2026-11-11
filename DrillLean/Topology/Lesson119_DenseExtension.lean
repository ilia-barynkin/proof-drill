import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.Topology.Lesson119

/-!
Урок 119. Разделимость и продолжение с плотного подмножества
Источник: Mathematics in Lean, 11.3 Topological spaces.

Предпосылки: №114,118; подтип A : Set X, coercion (↑) : A → X;
непрерывность на подпространстве и выбор функции из ∀ x, ∃ y.
T2Space гарантирует единственность предела невырожденного фильтра.
RegularSpace даёт базис замкнутых окрестностей; T3Space совмещает
регулярность с достаточной разделимостью для единственности предела.
Пусть A плотно и f : A → Y имеет предел вдоль A около каждой точки X.
Для T3Space Y эти пределы образуют непрерывное продолжение f.
Наличие предела в каждой точке — отдельная гипотеза, оно не следует
из одной непрерывности f. В этом уроке доказательство реконструируется
через открытый прообраз, замкнутые окрестности и единственность предела.
Можно использовать свои предыдущие задания этого урока.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

#check nhds_basis_opens'
#check closed_nhds_basis
#check Filter.HasBasis.tendsto_left_iff
#check Filter.HasBasis.tendsto_right_iff
#check mem_closure_iff_comap_neBot
#check tendsto_nhds_unique

example {X : Type*} [TopologicalSpace X] [RegularSpace X] (a : X) :
    (𝓝 a).HasBasis (fun s : Set X => s ∈ 𝓝 a ∧ IsClosed s) id :=
  closed_nhds_basis a

example {X : Type*} [TopologicalSpace X] {A : Set X} (hA : Dense A) (x : X) :
    (comap ((↑) : A → X) (𝓝 x)).NeBot := by
  simpa [mem_closure_iff_comap_neBot] using hA x

example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {f : A → Y} {φ : X → Y}
    (hφ : ∀ x, Tendsto f (comap (↑) (𝓝 x)) (𝓝 (φ x))) (a : A) :
    Tendsto f (𝓝 a) (𝓝 (φ a)) := by
  simpa [nhds_induced] using hφ a

/- 1. unique_limit
Дано:
  {X : Type*} [TopologicalSpace X] [T2Space X] {u : ℕ → X} {a b : X} (ha : Tendsto u atTop (𝓝 a)) (hb : Tendsto u atTop (𝓝 b))
Докажи:
  a = b

-/
-- Моё прочтение:
-- Здесь напиши theorem unique_limit и доказательство.

/- 2. open_lift
Дано:
  {X Y A : Type*} [TopologicalSpace X] {c : A → X} {f : A → Y} {x : X} {F : Filter Y} (h : Tendsto f (comap c (𝓝 x)) F) {V' : Set Y} (V'_in : V' ∈ F)
Докажи:
  ∃ V ∈ 𝓝 x, IsOpen V ∧ c ⁻¹' V ⊆ f ⁻¹' V'

-/
-- Моё прочтение:
-- Здесь напиши theorem open_lift и доказательство.

/- 3. extension_continuous
Дано:
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T3Space Y] {A : Set X} (hA : ∀ x, x ∈ closure A) {f : A → Y} (φ : X → Y) (hφ : ∀ x, Tendsto f (comap (↑) (𝓝 x)) (𝓝 (φ x)))
Докажи:
  Continuous φ

-/
-- Моё прочтение:
-- Здесь напиши theorem extension_continuous и доказательство.

/- 4. dense_extension
Дано:
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T3Space Y] {A : Set X} (hA : ∀ x, x ∈ closure A) {f : A → Y} (f_cont : Continuous f) (hf : ∀ x : X, ∃ c : Y, Tendsto f (comap (↑) (𝓝 x)) (𝓝 c))
Докажи:
  ∃ φ : X → Y, Continuous φ ∧ ∀ a : A, φ a = f a

-/
-- Моё прочтение:
-- Здесь напиши theorem dense_extension и доказательство.

/- По памяти: Почему comap окрестностей невырожден? В каком месте используется непрерывность исходной f? -/

end DrillLean.Topology.Lesson119
