import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.C11_Topology.Lesson124

/-!
Урок 124. Синтез: последовательности, компактность и непрерывность
Источник: Mathematics in Lean, 11.1–11.3 review.

Предпосылки: №116–123. Это повторение ранее введённых понятий.

Сходимость последовательности u : ℕ → X записывается
Tendsto u atTop (𝓝 a). Если все её члены лежат в s, предел a лежит
в closure s в любой топологии. Условие a ∈ s сильнее: его обеспечивает,
например, замкнутость s. Таким образом, гипотезы о множестве определяют,
можно ли сохранить принадлежность самому множеству, а не только его замыканию.

Обратный переход от точки замыкания к последовательности в s требует
дополнительного свойства пространства. Первая аксиома счётности
[FirstCountableTopology X] — достаточное условие: у каждой точки есть
счётный базис окрестностей. Это не означает счётность X или счётность
всех открытых множеств. Метрические пространства удовлетворяют этому условию.
Библиотечная лемма первого примера в общем виде использует более слабый
класс FrechetUrysohnSpace; первая счётность даёт нужный экземпляр автоматически.

Во втором примере встречается другой класс условий. Полное метрическое
пространство является пространством Бэра, поэтому счётное пересечение
плотных открытых множеств в нём плотно. Здесь важны и счётность семейства,
и открытость каждого множества; одной плотности членов семейства недостаточно.
[CompleteSpace X] относится к пределам фундаментальных последовательностей,
а Dense (U n) — к тому, что каждое U n встречает окрестности всех точек.

Сначала восстанови смысл нужных утверждений по памяти, затем проверяй
их точные условия в #check и Cheatsheet. В этом уроке разрешены библиотечные
теоремы, доказательства которых были целью предыдущих уроков; готовые
примеры показывают применение этих теорем к уже данным гипотезам.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

-- mem_closure_iff_seq_limit связывает принадлежность замыканию
-- с существованием последовательности в s, сходящейся к выбранной точке.
-- Слева точка уже фиксирована, справа выбирается функция u : ℕ → X.
#check mem_closure_iff_seq_limit
-- mem_of_tendsto требует замкнутость s, предел по невырожденному
-- фильтру и eventually-принадлежность s; результат — принадлежность предела s.
#check IsClosed.mem_of_tendsto
-- ContinuousAt.tendsto извлекает из непрерывности в x предел
-- Tendsto f (𝓝 x) (𝓝 (f x)); это связь фильтров окрестностей.
#check ContinuousAt.tendsto
-- dense_iInter_of_isOpen требует BaireSpace, счётный тип индексов,
-- открытость и плотность всех множеств; результат — плотность их пересечения.
#check dense_iInter_of_isOpen

-- Первая счётность предоставляет условия mem_closure_iff_seq_limit.
-- В её правой части свидетель — последовательность u, а две части ∧
-- подтверждают, что все u n лежат в s и что u стремится к a.
-- Лемма уже доказывает всю эквивалентность, поэтому дополнительного выбора u нет.
example {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {s : Set X} {a : X} :
    a ∈ closure s ↔ ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 a) :=
  mem_closure_iff_seq_limit

-- Из MetricSpace X и CompleteSpace X Lean получает BaireSpace X,
-- а ℕ имеет счётный тип. ho и hd имеют точно требуемые универсальные типы
-- открытости и плотности. dense_iInter_of_isOpen ho hd возвращает
-- Dense (⋂ n, U n); в этом примере общая теорема применяется целиком.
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
Сравни с №117 eventual_membership_closure: здесь заключение сильнее,
а условие T2Space Y нужно для перехода от компактности к замкнутости.
-/
-- Моё прочтение:
-- Здесь напиши theorem compact_image_limit и доказательство.

/- По памяти: Без подсказок назови точные предпосылки: единственность предела, последовательность к точке замыкания, замкнутость компакта. -/

end DrillLean.C11_Topology.Lesson124
