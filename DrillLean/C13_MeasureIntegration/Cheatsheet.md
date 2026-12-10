# Сводка: интегралы и мера

Справочник к [пояснениям](README.md), Lean/mathlib `v4.34.0`. Имена доступны после `import Mathlib`, `open Set Function Filter Topology MeasureTheory`, `open scoped Interval ENNReal`; для свёрток нужен `open Convolution`. Для `α` задана измеримая структура `[MeasurableSpace α]` и мера `μ : Measure α`. Векторные значения курса лежат в `E` со структурами `[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]`. Они обеспечивают норму, вещественное скалярное умножение и полноту.

`Integrable f μ` и `Measurable f` — утверждения о функции, `hf` соответствующего типа — доказательство, а `∫ x, f x ∂μ` — значение интеграла. В таблицах вызов получает доказательства условий и возвращает доказательство указанного результата. Пропущенные неявные аргументы Lean восстанавливает из их типов и ожидаемого результата; имена без нужного контекста не образуют самостоятельного файла.

## Интервальный интеграл

Здесь `a b : ℝ`, `f g : ℝ → E`, `c : E`; в формулах с `x`, `1/x` и логарифмом значения вещественные. Запись `a..b` задаёт ориентацию интеграла, а `[[a,b]]` — множество отрезка без ориентации. При опущенном `∂μ` используется мера `volume`.

| Формула / цель | Точное имя | Условия и вызов |
|---|---|---|
| $\int_a^b x=(b^2-a^2)/2$ | `integral_id` | `a b : ℝ`; `exact integral_id` |
| $\int_a^b c=(b-a)c$ | `intervalIntegral.integral_const` | `intervalIntegral.integral_const c`; в векторном случае результат `(b-a) • c` |
| $\int_b^a f=-\int_a^b f$ | `intervalIntegral.integral_symm` | `intervalIntegral.integral_symm a b`; отдельная интегрируемость не требуется |
| $\int_a^b 1/x=\log(b/a)$ | `integral_one_div` | `h : (0 : ℝ) ∉ [[a,b]]`; `integral_one_div h`; ненулевые концы сами по себе не дают `h` |
| Непрерывная функция интегрируема на отрезке | `Continuous.intervalIntegrable` | `hf : Continuous f`; `hf.intervalIntegrable a b` |
| Сумма интегралов | `intervalIntegral.integral_add` | `hf : IntervalIntegrable f μ a b`, `hg : IntervalIntegrable g μ a b`; `intervalIntegral.integral_add hf hg` |
| Производная по верхней границе | `intervalIntegral.integral_hasStrictDerivAt_right` | Для вещественной `f` и `hf : Continuous f`: `intervalIntegral.integral_hasStrictDerivAt_right (hf.intervalIntegrable a b) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt` |
| Интеграл заданной производной | `intervalIntegral.integral_eq_sub_of_hasDerivAt` | `F f : ℝ → ℝ`, `h : ∀ x ∈ [[a,b]], HasDerivAt F (f x) x`, `hi : IntervalIntegrable f volume a b`; `intervalIntegral.integral_eq_sub_of_hasDerivAt h hi`; результат `F b - F a` |

В первой части основной теоремы результат имеет тип `HasStrictDerivAt (fun u ↦ ∫ x in a..u, f x) (f b) b`. Слово `right` в имени означает переменную **верхнюю границу** интеграла, а не односторонний предел. Три переданных доказательства обеспечивают интегрируемость на промежутке, локальную ae-сильную измеримость около `b` и непрерывность в `b`.

Если полученный результат назван `hF`, то `hF.hasDerivAt` доказывает обычную производную, а `hF.hasDerivAt.deriv` — равенство значения `deriv` числу `f b`. Последний переход допустим, потому что существование производной уже доказано.

## Сигма-алгебра и мера

В строках об операциях `s t : Set α`, `hs : MeasurableSet s`, `ht : MeasurableSet t`. Для прообраза `f : α → β`, на `β` тоже задана измеримая структура, а `s : Set β`. Для счётных семейств `s : ι → Set α`; это уже функция, а не одно множество.

| Утверждение | Точное имя | Условия / вызов |
|---|---|---|
| Измеримость пустого/всего множества | `MeasurableSet.empty`, `MeasurableSet.univ` | Тип множества надо указать или дать контекстом |
| Дополнение и разность | `MeasurableSet.compl`, `MeasurableSet.diff` | `hs.compl`, `hs.diff ht` |
| Счётное объединение / пересечение | `MeasurableSet.iUnion`, `MeasurableSet.iInter` | `[Countable ι]`, `hs : ∀ i, MeasurableSet (s i)`; `MeasurableSet.iUnion hs` и `MeasurableSet.iInter hs`; используемый в уроке `Encodable ι` обеспечивает `Countable ι` |
| Прообраз измеримого множества | `MeasurableSet.preimage` | `hs : MeasurableSet s`, `hf : Measurable f`; `hs.preimage hf` |
| Продолжение меры | `measure_eq_iInf` | `measure_eq_iInf s`; инфимум по измеримым надмножествам `s` |
| Субаддитивность | `measure_iUnion_le` | `s : ℕ → Set α`; `measure_iUnion_le s`; измеримость не требуется |
| Счётная аддитивность | `MeasureTheory.Measure.m_iUnion` | `hs : ∀ n, MeasurableSet (s n)`, `hd : Pairwise (Disjoint on s)`; `μ.m_iUnion hs hd` |
| Совмещение ae-условий | `Filter.Eventually.and` | `hP : ∀ᵐ x ∂μ, P x`, `hQ : ∀ᵐ x ∂μ, Q x`; `hP.and hQ : ∀ᵐ x ∂μ, P x ∧ Q x` |

`∀ᵐ x ∂μ, P x` — обозначение для `∀ᶠ x in ae μ, P x`. Оно утверждает нулевую меру множества исключений. `f =ᵐ[μ] g` означает `∀ᵐ x ∂μ, f x = g x`, а не равенство функций во всех точках.

При цели `∀ᵐ x ∂μ, R x` тактика `filter_upwards [hP, hQ] with x hx hy` использует совместное выполнение двух ae-условий. Остаются `x : α`, `hx : P x`, `hy : Q x` и цель `R x` — точечное следствие этих условий. Тактика не доказывает `R x` сама и не утверждает исходные свойства для всех точек пространства.

## Интеграл Бохнера

`AEStronglyMeasurable f μ` допускает изменение `f` на множестве меры ноль, после которого функция должна быть пределом простых измеримых функций. `Integrable f μ` дополнительно требует конечности интеграла нормы. Интеграл определён и без этого доказательства, но тогда некоторые правила, например аддитивность, нельзя применять без проверки условий.

| Утверждение | Точное имя | Условия / вызов |
|---|---|---|
| Линейность по сумме | `MeasureTheory.integral_add` | `hf : Integrable f μ`, `hg : Integrable g μ`; `integral_add hf hg` |
| Константа на множестве | `MeasureTheory.setIntegral_const` | `setIntegral_const c`; результат `(μ s).toReal • c`, конечность меры не нужна для этого тотального равенства |
| Бесконечность при `toReal` | `ENNReal.toReal_top` | `(⊤ : ℝ≥0∞).toReal = 0` |
| Ae-равные функции имеют равные интегралы | `MeasureTheory.integral_congr_ae` | `h : f =ᵐ[μ] g`; `integral_congr_ae h`; отдельная интегрируемость не требуется |
| Неинтегрируемый случай | `MeasureTheory.integral_undef` | `h : ¬ Integrable f μ`; `integral_undef h` |
| Интегрируемость по мажоранте нормы | `MeasureTheory.Integrable.mono'` | `hb : Integrable bound μ`, `hm : AEStronglyMeasurable f μ`, `h : ∀ᵐ x ∂μ, ‖f x‖ ≤ bound x`; `hb.mono' hm h` |

## Предельный переход

Пусть `F : ℕ → α → E` — последовательность функций, `f : α → E` — её предполагаемый предел, `bound : α → ℝ` — одна общая граница норм. В `F n x` сначала выбран индекс, потом точка. При фиксированном `x` выражение `fun n ↦ F n x` имеет тип `ℕ → E`.

| Цель | Точное имя | Аргументы в порядке вызова |
|---|---|---|
| Ae-сильная измеримость предела | `aestronglyMeasurable_of_tendsto_ae` | `atTop`, затем `hm : ∀ n, AEStronglyMeasurable (F n) μ`, затем `hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))` |
| Сходимость интегралов | `MeasureTheory.tendsto_integral_of_dominated_convergence` | `bound`, `hm`, `hb : Integrable bound μ`, `hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x`, `hlim` |

Вызов `tendsto_integral_of_dominated_convergence bound hm hb hbound hlim` возвращает `Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ))`. Отдельная гипотеза интегрируемости предела и интегрируемости каждого `F n` не являются входами этой формулировки: нужные свойства следуют из **совокупности** измеримости, общей интегрируемой границы, оценки и сходимости. Одной мажоранты без остальных входов недостаточно.

## Фубини и свёртка

Пусть `[MeasurableSpace β]`, `ν : Measure β`. Для двух первых строк достаточно используемых в курсе `[SigmaFinite μ] [SigmaFinite ν]`; библиотека требует более общие `[SFinite μ] [SFinite ν]`. `SigmaFinite` задаёт счётное покрытие множествами конечной меры, `SFinite` — представление меры счётной суммой конечных мер. Первая структура предоставляет вторую.

| Цель | Точное имя | Условия и вызов |
|---|---|---|
| Интеграл на произведении | `MeasureTheory.integral_prod` | `f : α × β → E`, `hf : Integrable f (μ.prod ν)`; при `SigmaFinite` обеих мер `integral_prod f hf` |
| Перестановка порядка | `MeasureTheory.integral_integral_swap` | `f : α → β → E`, `hf : Integrable (Function.uncurry f) (μ.prod ν)`; `integral_integral_swap hf` |
| Обычная свёртка | `MeasureTheory.convolution` | `f g : ℝ → ℝ`; `(f ⋆ g) x = ∫ t, f t * g (x-t)` доказывается `rfl` |
| Общая свёртка | `MeasureTheory.convolution` | `L : E →L[ℝ] F →L[ℝ] G`, мера `ν` на типе `H` с `[Sub H]`; `(f ⋆[L, ν] g) x = ∫ t, L (f t) (g (x-t)) ∂ν` доказывается `rfl` |

В первой строке `f` принимает пару `(x, y)`. Во второй она принимает два аргумента, поэтому для условия интегрируемости используется `Function.uncurry f`: эта функция посылает пару в `f x y`. Условие на интеграл по произведению нельзя заменить одной интегрируемостью каждого сечения без дополнительного обоснования.

Для общей свёртки `f : H → E`, `g : H → F`, `x : H`; на `H` нужны измеримая структура и операция вычитания. В выражении `L (f t) (g (x-t))` первый аргумент `L` даёт непрерывный линейный оператор, второй — его значение в `G`. Значения лежат в нормированных пространствах, а результирующее `G` в контексте курса — полное вещественное нормированное пространство. `rfl` подтверждает только совпадение с определением свёртки; интегрируемость этим не доказывается.

## Замена переменной

Контекст: конечномерное нормированное вещественное `E`, `[MeasurableSpace E] [BorelSpace E]`, `μ : Measure E`, `[μ.IsAddHaarMeasure]`, полное нормированное вещественное `F`. Пусть `s : Set E` — область, `f : E → E` — замена координат, `fprime : E → E →L[ℝ] E` — семейство предполагаемых производных, `g : E → F` — подынтегральная функция. `fprime x` возвращает оператор, а его применение к приращению возвращает вектор.

| Цель / роль | Точное имя | Условия и вызов |
|---|---|---|
| Определитель оператора | `ContinuousLinearMap.det` | `(fprime x).det : ℝ` |
| Замена переменной | `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul` | `hs : MeasurableSet s`, `hf : ∀ x ∈ s, HasFDerivWithinAt f (fprime x) s x`, `hi : InjOn f s`; вызов `integral_image_eq_integral_abs_det_fderiv_smul μ hs hf hi g` |
| Перейти к производной на $s$ | `HasFDerivAt.hasFDerivWithinAt` | `(hf x).hasFDerivWithinAt` при обычной производной в `x` |
| Заменить выражение под интегралом по $s$ | `MeasureTheory.setIntegral_congr_fun` | `hs : MeasurableSet s`, затем доказательство `∀ x ∈ s, u x = v x`; `setIntegral_congr_fun hs h` |

Результат формулы: `(∫ y in f '' s, g y ∂μ) = ∫ x in s, |(fprime x).det| • g (f x) ∂μ`. Эта версия не просит отдельные предположения `Integrable`; это точное тотальное равенство в принятой конструкции интеграла. Не добавляй ненужные условия к вызову и не считай из-за этого любой исходный классический интеграл конечным.
