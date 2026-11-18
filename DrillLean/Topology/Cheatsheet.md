# Топология: типы, условия и имена

Справочник к [README.md](README.md), проверенный с Lean/mathlib `v4.34.0`. Для коротких имён предполагаются `import Mathlib` и `open Set Filter Topology`. Условия в таблицах достаточны для указанных вызовов; некоторые библиотечные леммы работают в более общем контексте.

Если `e : P ↔ Q`, то `e.mp` принимает доказательство `P` и возвращает доказательство `Q`; `e.mpr` действует обратно. Запись `∀ᶠ x in F, P x` является утверждением о большом множестве фильтра, а `hP : ∀ᶠ x in F, P x` — его доказательством.

## Фильтры и пределы

Здесь `F : Filter X`, `G : Filter Y`, `H : Filter Z`, `f : X → Y`, `g : Y → Z`. Свойства `P Q : X → Prop` относятся к одному типу `X`. Топология для самого определения `Tendsto f F G` не требуется: оно означает `map f F ≤ G`.

| Данные и математический смысл | Имя или вызов | Результат |
|---|---|---|
| `s t : Set X`, главный фильтр `𝓟 s` | `Filter.mem_principal` | `t ∈ 𝓟 s ↔ s ⊆ t`; большое множество содержит всё `s` |
| `P : ℕ → Prop`, `h : ∀ᶠ n in atTop, P n` | `Filter.eventually_atTop.mp h` | `∃ N, ∀ n ≥ N, P n`; выбирается один порог для всего хвоста |
| `hP : ∀ᶠ x in F, P x`, `hQ : ∀ᶠ x in F, Q x` | `hP.and hQ` | `∀ᶠ x in F, P x ∧ Q x`; используется пересечение больших множеств |
| Дано `hP` и `hPQ : ∀ x, P x → Q x` | `hP.mono hPQ` | `∀ᶠ x in F, Q x`; надмножество большого множества тоже большое |
| `h : ∀ x, P x` | `Filter.Eventually.of_forall h` | `∀ᶠ x in F, P x` для любого `F`; утверждение верно на всём `X` |
| `hf : Tendsto f F G`, `hg : Tendsto g G H` | `hg.comp hf` | `Tendsto (g ∘ f) F H`; промежуточный фильтр `G` совпадает |
| Двойной перенос вперёд | `Filter.map_map` | `map g (map f F) = map (g ∘ f) F` |
| Перенос неравенства между типами | `Filter.map_le_iff_le_comap` | `map f F ≤ G ↔ F ≤ comap f G` |
| `u v : X → Y`, `h : u =ᶠ[F] v` | `tendsto_congr' h` | `Tendsto u F G ↔ Tendsto v F G`; функции совпадают на большом множестве |
| Топологии на `X,Y`, `x : X`, `y : Y` | `nhds_prod_eq` | `𝓝 (x,y) = 𝓝 x ×ˢ 𝓝 y`; справа произведение фильтров |
| `hF : F.HasBasis p s`, `hG : G.HasBasis q t` | `hF.tendsto_iff hG` | Предел равносилен `∀ j, q j → ∃ i, p i ∧ ∀ x ∈ s i, f x ∈ t j` |
| `x : ℝ` | `nhds_basis_Ioo_pos x` | Базис `𝓝 x` из интервалов `Ioo (x - ε) (x + ε)` при `0 < ε` |

В строке о базисах `s : ι → Set X`, `p : ι → Prop`, `t : κ → Set Y`, `q : κ → Prop`. Сначала задаётся допустимое выходное множество `t j`, затем подбирается входное `s i`; индекс `i` может зависеть от `j`.

## Метрика и непрерывность

Здесь `[MetricSpace X] [MetricSpace Y]`, `f g : X → Y`, `s : Set X`, `a x : X`, `r ε : ℝ`, `u : ℕ → X`. Метрика уже предоставляет топологию и окрестности `𝓝 a`.

| Данные и математический смысл | Имя или вызов | Результат |
|---|---|---|
| `hu : Tendsto u atTop (𝓝 a)` | `Metric.tendsto_atTop.mp hu` | `∀ ε > 0, ∃ N, ∀ n ≥ N, dist (u n) a < ε` |
| `hf : ContinuousAt f a` | `Metric.continuousAt_iff.mp hf` | Для каждого `ε > 0` существует `δ > 0`, из `dist x a < δ` следует `dist (f x) (f a) < ε` |
| Непрерывность во всех точках | `Metric.continuous_iff` | `Continuous f` равносильно условию ε–δ для каждой точки; `δ` может зависеть от точки |
| `hf : Continuous f`, `hg : Continuous g` | `hf.dist hg` (`Continuous.dist`) | `Continuous (fun x => dist (f x) (g x))`; значение функции — вещественное число |
| `hs : IsOpen s`, `hx : x ∈ s` | `Metric.isOpen_iff.mp hs x hx` | `∃ ε > 0, Metric.ball x ε ⊆ s` |
| `ha : a ∈ closure s`, `hε : 0 < ε` | `Metric.mem_closure_iff.mp ha ε hε` | `∃ b ∈ s, dist a b < ε`; точка `b` может зависеть от радиуса |
| `hr : 0 < r` | `Metric.mem_ball_self hr` | `x ∈ Metric.ball x r`; центр `x` выводится из цели |
| `hr : 0 ≤ r` | `Metric.mem_closedBall_self hr` | `x ∈ Metric.closedBall x r`; нулевой радиус допустим |

## Замкнутость, компактность и полнота

Для первых строк достаточно топологии на `X`; дополнительные структуры указаны отдельно. Если `s : Set X`, то `hs : IsCompact s` — доказательство компактности, `hne : s.Nonempty` — отдельное доказательство наличия точки в `s`.

| Данные и математический смысл | Имя или вызов | Результат |
|---|---|---|
| `hs : IsClosed s`, `u : A → X`, `F : Filter A`, `[NeBot F]`, `hu : Tendsto u F (𝓝 a)`, `hm : ∀ᶠ i in F, u i ∈ s` | `hs.mem_of_tendsto hu hm` | `a ∈ s`; без `NeBot F` сходимость могла бы быть вырожденной |
| `a b : ℝ` | `isCompact_Icc` | `IsCompact (Icc a b)`; если `b < a`, отрезок пуст, но по-прежнему компактен |
| `[FirstCountableTopology X]`, `hs : IsCompact s`, `u : ℕ → X`, `hu : ∀ n, u n ∈ s` | `hs.tendsto_subseq hu` | `∃ a ∈ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a)`; метрика обеспечивает нужную первую счётность |
| `hs : IsCompact s`, `hne : s.Nonempty`, `f : X → ℝ`, `hf : ContinuousOn f s` | `hs.exists_isMinOn hne hf`, `hs.exists_isMaxOn hne hf` | Точка в `s`, в которой достигается минимум или максимум; `IsMinOn f s a` означает `∀ x ∈ s, f a ≤ f x` |
| Метрики на `X,Y`, `[CompactSpace X]`, `hf : Continuous f` | `CompactSpace.uniformContinuous_of_continuous hf` | `UniformContinuous f`; одно `δ` подходит всем точкам области |
| `[MetricSpace X]`, `u : ℕ → X` | `Metric.cauchySeq_iff` | `CauchySeq u ↔ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε` |
| Тот же контекст | `Metric.cauchySeq_iff'` | Эквивалентная проверка с `dist (u n) (u N) < ε` для всех `n ≥ N`; это отдельная доказанная эквивалентность |
| `[MetricSpace X] [CompleteSpace X]`, `hu : CauchySeq u` | `cauchySeq_tendsto_of_complete hu` | `∃ a, Tendsto u atTop (𝓝 a)`; полнота даёт существование предела |
| `[BaireSpace X] [Countable ι]`, `U : ι → Set X`, `ho : ∀ i, IsOpen (U i)`, `hd : ∀ i, Dense (U i)` | `dense_iInter_of_isOpen ho hd` | `Dense (⋂ i, U i)`; полное метрическое пространство предоставляет `BaireSpace` |

## Общая топология

Здесь `[TopologicalSpace X] [TopologicalSpace Y]`, `f : X → Y`, `s : Set X`, `x : X`. В записи `TopologicalSpace.coinduced f TX` топология `TX` дана на источнике; результат является топологией на цели `Y`.

| Данные и математический смысл | Имя или вызов | Результат |
|---|---|---|
| `hf : Continuous f`, `V : Set Y`, `hV : IsOpen V` | `continuous_def.mp hf V hV` | `IsOpen (f ⁻¹' V)` |
| `hs : s ∈ 𝓝 x` | `mem_nhds_iff.mp hs` | `∃ t, t ⊆ s ∧ IsOpen t ∧ x ∈ t`; сама окрестность `s` может не быть открытой |
| Произвольная точка `x` | `nhds_basis_opens' x` | Базис `𝓝 x` из множеств `t`, удовлетворяющих `t ∈ 𝓝 x ∧ IsOpen t` |
| Дополнительно `[RegularSpace X]` | `closed_nhds_basis x` | Базис `𝓝 x` из замкнутых окрестностей |
| `g : Y → Z`, `TX : TopologicalSpace X` | `coinduced_compose` | `coinduced g (coinduced f TX) = coinduced (g ∘ f) TX` |
| `TX`, `TY` — действующие топологии на источнике и цели | `continuous_iff_coinduced_le` | `Continuous f ↔ TopologicalSpace.coinduced f TX ≤ TY`; порядок топологий обратен включению открытых множеств |
| `[T2Space X]`, `u : A → X`, `F : Filter A`, `[NeBot F]`, `ha : Tendsto u F (𝓝 a)`, `hb : Tendsto u F (𝓝 b)` | `tendsto_nhds_unique ha hb` | `a = b`; нужны одна функция и один исходный фильтр |
| `hx : x ∈ closure s` | `mem_closure_iff_comap_neBot.mp hx` | `NeBot (comap ((↑) : s → X) (𝓝 x))`; этот фильтр живёт на подтипе `s` |
| `[FirstCountableTopology X]`, `ha : a ∈ closure s` | `mem_closure_iff_seq_limit.mp ha` | `∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 a)`; лемме достаточно более общего `FrechetUrysohnSpace` |
| `hs : IsCompact s`, `hf : Continuous f` | `hs.image hf` | `IsCompact (f '' s)`; хаусдорфовость не требуется |
| `hs : IsCompact s`, дополнительно `[T2Space X]` | `hs.isClosed` | `IsClosed s`; здесь условие разделимости уже существенно |
| `hs : IsCompact s`, `U : ι → Set X`, `hU : ∀ i, IsOpen (U i)`, `hc : s ⊆ ⋃ i, U i` | `hs.elim_finite_subcover U hU hc` | `∃ t : Finset ι, s ⊆ ⋃ i ∈ t, U i`; выбираются конечное множество индексов и доказательство покрытия |

В №117,119,120 некоторые задания требуют самостоятельно восстановить доказательство. Таблица объясняет библиотечные утверждения и их условия; использование готового большого результата не заменяет указанную в задании реконструкцию.
