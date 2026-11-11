import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.Topology.Lesson116

/-!
Урок 116. Замкнутость, компактность и равномерность
Источник: Mathematics in Lean, 11.2 Metric spaces.

Предпосылки: №115; ограниченные кванторы и непустота множеств.
IsClosed s означает открытость дополнения. Предел последовательности из s
лежит в s, если s замкнуто. Компактность в метрическом пространстве даёт
сходящуюся подпоследовательность и достижение экстремумов непрерывной функции.
StrictMono φ гарантирует, что u ∘ φ — подпоследовательность с растущими индексами.
Непустота нужна для существования точки минимума, но не для компактности.
CompactSpace X означает компактность всего пространства; CompleteSpace X — другое свойство.
Равномерная непрерывность выбирает одну δ для всех пар точек.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

#check IsCompact.tendsto_subseq
#check IsCompact.exists_isMinOn
#check IsCompact.exists_isMaxOn
#check CompactSpace.uniformContinuous_of_continuous

example : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc

example {X : Type*} [MetricSpace X] {s : Set X} (hs : IsClosed s)
    {u : ℕ → X} {a : X} (hu : Tendsto u atTop (𝓝 a)) (hus : ∀ n, u n ∈ s) :
    a ∈ s := hs.mem_of_tendsto hu (Eventually.of_forall hus)

example {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} :
    UniformContinuous f ↔ ∀ ε > 0, ∃ δ > 0, ∀ {a b : X},
      dist a b < δ → dist (f a) (f b) < ε := Metric.uniformContinuous_iff

/- 1. compact_closed
Дано:
  {X : Type*} [MetricSpace X] {s : Set X} (hs : IsCompact s)
Докажи:
  IsClosed s

-/
-- Моё прочтение:
-- Здесь напиши theorem compact_closed и доказательство.

/- 2. compact_subsequence
Дано:
  {X : Type*} [MetricSpace X] {s : Set X} {u : ℕ → X} (hs : IsCompact s) (hu : ∀ n, u n ∈ s)
Докажи:
  ∃ a ∈ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a)

-/
-- Моё прочтение:
-- Здесь напиши theorem compact_subsequence и доказательство.

/- 3. both_extrema
Дано:
  {X : Type*} [MetricSpace X] {s : Set X} (hs : IsCompact s) (hne : s.Nonempty) {f : X → ℝ} (hf : ContinuousOn f s)
Докажи:
  (∃ a ∈ s, ∀ x ∈ s, f a ≤ f x) ∧ (∃ b ∈ s, ∀ x ∈ s, f x ≤ f b)

-/
-- Моё прочтение:
-- Здесь напиши theorem both_extrema и доказательство.

/- 4. compact_uniform
Дано:
  {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] {f : X → Y} (hf : Continuous f)
Докажи:
  UniformContinuous f
Основной уровень: применение теоремы. Реконструкция доказательства через
компакт Kε описана в README как дополнительное чтение, не как решённое упражнение.
-/
-- Моё прочтение:
-- Здесь напиши theorem compact_uniform и доказательство.

/- По памяти: Почему нужны hne и компактность? Является ли замкнутое множество в ℝ автоматически компактным? -/

end DrillLean.Topology.Lesson116
