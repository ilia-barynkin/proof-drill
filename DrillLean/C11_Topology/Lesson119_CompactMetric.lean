import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.C11_Topology.Lesson119

/-!
Урок 119. Замкнутость, компактность и равномерность
Источник: Mathematics in Lean, 11.2 Metric spaces.

Предпосылки: №118, ограниченные кванторы и непустота множеств.

IsClosed s — утверждение, что дополнение s открыто. В метрическом
пространстве это обеспечивает сохранение принадлежности при переходе
к пределу: если последовательность в конце концов лежит в s и сходится
к a, то a тоже лежит в s. Доказательство замкнутости hs и доказательство
сходимости hu играют разные роли; ни одно из них не заменяет условие
о принадлежности членов последовательности s.

IsCompact s — свойство множества; CompactSpace X — утверждение
о компактности всего пространства X, передаваемое как экземпляр класса.
В метрическом пространстве из последовательности в компактном множестве
можно выбрать сходящуюся подпоследовательность с пределом в этом множестве.
Её индексы задаёт φ : ℕ → ℕ, а StrictMono φ требует строгого возрастания:
это исключает повторение одного и того же индекса.

Непрерывная вещественная функция на непустом компакте достигает минимума
и максимума. Гипотеза непустоты необходима для выбора точки экстремума:
пустое множество компактно, но выбрать в нём точку невозможно.
CompleteSpace X — другое свойство: существование предела для каждой
фундаментальной последовательности. Само по себе оно не даёт компактности.

UniformContinuous f в метрическом случае выбирает для каждого ε > 0
одно δ > 0, подходящее всем точкам области одновременно. При обычной
непрерывности δ может зависеть от точки. На компактной области непрерывная
функция между метрическими пространствами равномерно непрерывна.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

-- tendsto_subseq принимает компактность s и ∀ n, u n ∈ s.
-- Результат содержит предел a ∈ s, функцию индексов φ, StrictMono φ
-- и сходимость u ∘ φ. Метрическая структура даёт нужную первую счётность.
#check IsCompact.tendsto_subseq
-- exists_isMinOn требует компактность, непустоту s и ContinuousOn f s;
-- результат предъявляет x ∈ s с минимальным значением f на s.
#check IsCompact.exists_isMinOn
-- exists_isMaxOn предъявляет точку максимума при соответствующих
-- условиях. Для вещественной функции условия порядка и топологии выполняются.
#check IsCompact.exists_isMaxOn
-- Теорема использует CompactSpace области и непрерывность f
-- для получения UniformContinuous f. Метрические пространства
-- предоставляют требуемые в общем типе равномерные структуры.
#check CompactSpace.uniformContinuous_of_continuous

-- Icc (0 : ℝ) 1 — замкнутый отрезок [0,1]. Лемма isCompact_Icc
-- даёт компактность вещественного замкнутого отрезка; концы выводятся из цели.
example : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc

-- hus утверждает принадлежность каждого u n множеству s.
-- Eventually.of_forall hus превращает это в eventually-принадлежность
-- по atTop. hs.mem_of_tendsto принимает предел hu и это eventual-условие;
-- невырожденность atTop на ℕ известна Lean. Результат имеет тип a ∈ s.
example {X : Type*} [MetricSpace X] {s : Set X} (hs : IsClosed s)
    {u : ℕ → X} {a : X} (hu : Tendsto u atTop (𝓝 a)) (hus : ∀ n, u n ∈ s) :
    a ∈ s := hs.mem_of_tendsto hu (Eventually.of_forall hus)

-- Metric.uniformContinuous_iff уже имеет выписанную эквивалентность.
-- После выбора ε и δ квантор охватывает все a и b, поэтому δ
-- не зависит от пары точек. Это отличает результат от ContinuousAt.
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

end DrillLean.C11_Topology.Lesson119
