# Топология: утверждение → текущий API

Lean/mathlib `v4.34.0`. Контекст: `import Mathlib`, `open Set Filter Topology`. В таблицах все функции и множества имеют указанные в строке типы; локальные имена `h`, `hf`, `hs` обозначают соответствующие гипотезы. Предпосылки ниже — достаточные для приведённых вызовов, не заявление о минимальных математических предпосылках.

## Фильтры и пределы

| Математическое утверждение | Лемма/определение | Условия и короткий вызов |
|---|---|---|
| $t\in\mathcal P(s)\iff s\subseteq t$ | `Filter.mem_principal` | `s t : Set α`; `show t ∈ 𝓟 s ↔ s ⊆ t from Iff.rfl` |
| eventually на ℕ — некоторый хвост | `Filter.eventually_atTop` | `P : ℕ → Prop`; `eventually_atTop.mp h` даёт `∃ N, ∀ n ≥ N, P n` |
| Конъюнкция eventually | `Filter.Eventually.and` | `hP : ∀ᶠ x in F, P x`, `hQ : ∀ᶠ x in F, Q x`; `hP.and hQ` |
| Следствие eventually | `Filter.Eventually.mono` | `h.mono (fun x hx => ...)` |
| Истинно всюду ⇒ eventually | `Filter.Eventually.of_forall` | `Eventually.of_forall (fun x => ...)` |
| Предел композиции | `Filter.Tendsto.comp` | `hf : Tendsto f F G`, `hg : Tendsto g G H`; `hg.comp hf` |
| map композиции | `Filter.map_map` | `map g (map f F) = map (g ∘ f) F`; `rw [map_map]` |
| Сопряжение map/comap | `Filter.map_le_iff_le_comap` | `map f F ≤ G ↔ F ≤ comap f G`; `rw [map_le_iff_le_comap]` |
| Замена eventually равной функции | `tendsto_congr'` | `h : u =ᶠ[F] v`; `tendsto_congr' h` |
| Окрестности пары | `nhds_prod_eq` | Топологии на компонентах; `rw [nhds_prod_eq]` |
| Предел по базисам | `Filter.HasBasis.tendsto_iff` | `hF : F.HasBasis p s`, `hG : G.HasBasis q t`; `hF.tendsto_iff hG` |
| Базис вещественных интервалов | `nhds_basis_Ioo_pos` | `x : ℝ`; `nhds_basis_Ioo_pos x` |

## Метрика, непрерывность и компактность

| Математическое утверждение | Лемма | Условия и вызов |
|---|---|---|
| $u_n\to a$ через ε и N | `Metric.tendsto_atTop` | `[MetricSpace X]`; `rw [Metric.tendsto_atTop] at hu` |
| Непрерывность в точке через ε–δ | `Metric.continuousAt_iff` | Метрики на области и кодомене; `.mp hf` |
| Непрерывность во всех точках | `Metric.continuous_iff` | Метрики; `rw [Metric.continuous_iff]` |
| Непрерывность расстояния двух функций | `Continuous.dist` | `hf`, `hg` непрерывны, метрический кодомен; `hf.dist hg` |
| Открытое содержит шар около каждой своей точки | `Metric.isOpen_iff` | `[MetricSpace X]`; `Metric.isOpen_iff.mp hs x hx` |
| Точка замыкания через шары | `Metric.mem_closure_iff` | `[MetricSpace X]`; `Metric.mem_closure_iff.mp hx ε hε` |
| Положительный шар содержит центр | `Metric.mem_ball_self` | `hr : 0 < r`; `Metric.mem_ball_self hr` |
| Неотрицательный замкнутый шар содержит центр | `Metric.mem_closedBall_self` | `hr : 0 ≤ r`; `Metric.mem_closedBall_self hr` |
| Предел eventually лежащих в замкнутом множестве | `IsClosed.mem_of_tendsto` | `hs : IsClosed s`, `hu : Tendsto u F (𝓝 a)`, `[NeBot F]`; `hs.mem_of_tendsto hu hmem` |
| Компактность отрезка ℝ | `isCompact_Icc` | `isCompact_Icc : IsCompact (Icc a b)`; не нужно `a ≤ b` |
| Сходящаяся подпоследовательность | `IsCompact.tendsto_subseq` | Метрическое пространство, `hs : IsCompact s`, `hu : ∀ n, u n ∈ s`; `hs.tendsto_subseq hu` |
| Достижение минимума / максимума | `IsCompact.exists_isMinOn`, `.exists_isMaxOn` | `hne : s.Nonempty`, `hf : ContinuousOn f s`, `f : X → ℝ`; `hs.exists_isMinOn hne hf` |
| Гейне–Кантор | `CompactSpace.uniformContinuous_of_continuous` | `[CompactSpace X]`, метрики, `hf : Continuous f`; `CompactSpace.uniformContinuous_of_continuous hf` |
| Фундаментальность через ε | `Metric.cauchySeq_iff`, `Metric.cauchySeq_iff'` | Второй вариант сравнивает `u n` с `u N`; `rw [Metric.cauchySeq_iff']` |
| Полнота даёт предел | `cauchySeq_tendsto_of_complete` | `[CompleteSpace X]`, `hu : CauchySeq u`; `cauchySeq_tendsto_of_complete hu` |
| Бэр как готовая теорема | `dense_iInter_of_isOpen` | Полное метрическое пространство даёт `BaireSpace`; счётное семейство, `ho`, `hd`; `dense_iInter_of_isOpen ho hd` |

## Общая топология

| Утверждение | API | Условия и вызов |
|---|---|---|
| Непрерывность через открытые прообразы | `continuous_def` | Топологические пространства; `continuous_def.mp hf U hU` |
| Окрестность содержит открытое множество | `mem_nhds_iff` | `mem_nhds_iff.mp hs` даёт `∃ t, t ⊆ s ∧ IsOpen t ∧ x ∈ t` |
| Открытый базис окрестностей | `nhds_basis_opens'` | `(nhds_basis_opens' x)` |
| Замкнутый базис окрестностей | `closed_nhds_basis` | `[RegularSpace X]`; `closed_nhds_basis x` |
| Композиция coinduced | `coinduced_compose` | Явные топологии; см. №118 `coinduced_composition` |
| Непрерывность через coinduced | `continuous_iff_coinduced_le` | `Continuous f ↔ TopologicalSpace.coinduced f TX ≤ TY` |
| Единственность предела | `tendsto_nhds_unique` | `[T2Space X]`, невырожденный исходный фильтр; `tendsto_nhds_unique ha hb` |
| Плотность даёт невырожденный comap | `mem_closure_iff_comap_neBot` | Вложение подтипа; см. исполняемый пример №119 |
| Замыкание через последовательности | `mem_closure_iff_seq_limit` | `[FirstCountableTopology X]`; `.mp ha` |
| Непрерывный образ компакта | `IsCompact.image` | Только топологии; `hs.image hf` |
| Компакт замкнут | `IsCompact.isClosed` | `[T2Space X]`; `hs.isClosed` |
| Конечное подпокрытие | `IsCompact.elim_finite_subcover` | `U : ι → Set X`, `hU : ∀ i, IsOpen (U i)`, `hcover : s ⊆ ⋃ i, U i`; `hs.elim_finite_subcover U hU hcover` |

В №117,119,120 цель отдельных заданий — реконструкция длинного доказательства. Эта таблица не отменяет явно указанного в задании требования восстановить соответствующий аргумент.
