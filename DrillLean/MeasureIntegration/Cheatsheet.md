# Сводка: интегралы и мера

Проверено на Lean/mathlib `v4.34.0`. Общий контекст: `import Mathlib`, `open Set Function Filter Topology MeasureTheory`, `open scoped Interval ENNReal`; для свёрток `open Convolution`. Для `α`: `[MeasurableSpace α]`, `μ : Measure α`. Для векторных значений курса: `[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]`. Это достаточный общий контекст, не утверждение о минимальности каждой гипотезы.

## Интервальный интеграл

| Формула / цель | Точное имя | Условия и вызов |
|---|---|---|
| $\int_a^b x=(b^2-a^2)/2$ | `integral_id` | `a b : ℝ`; `exact integral_id` |
| $\int_a^b c=(b-a)c$ | `intervalIntegral.integral_const` | `intervalIntegral.integral_const c`; в векторном случае результат `(b-a) • c` |
| $\int_b^a f=-\int_a^b f$ | `intervalIntegral.integral_symm` | `intervalIntegral.integral_symm a b`; отдельная интегрируемость не требуется |
| $\int_a^b 1/x=\log(b/a)$ | `integral_one_div` | `h : (0 : ℝ) ∉ [[a,b]]`; `... h` |
| Непрерывная функция интегрируема на отрезке | `Continuous.intervalIntegrable` | `hf : Continuous f`; `hf.intervalIntegrable a b` |
| Сумма интегралов | `intervalIntegral.integral_add` | `hf : IntervalIntegrable f μ a b`, `hg : IntervalIntegrable g μ a b`; `... hf hg` |
| Строгая производная первообразной справа | `intervalIntegral.integral_hasStrictDerivAt_right` | Для `hf : Continuous f`: `... (hf.intervalIntegrable a b) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt` |
| Интеграл заданной производной | `intervalIntegral.integral_eq_sub_of_hasDerivAt` | `h : ∀ x ∈ [[a,b]], HasDerivAt F (f x) x`, `hi : IntervalIntegrable f volume a b`; `... h hi`; результат `F b - F a` |

В первой части основной теоремы `HasStrictDerivAt.hasDerivAt` и затем `HasDerivAt.deriv` переводят строгое утверждение к значению `deriv`. Порядок переходов важен.

## Сигма-алгебра и мера

| Утверждение | Точное имя | Условия / вызов |
|---|---|---|
| Измеримость пустого/всего множества | `MeasurableSet.empty`, `MeasurableSet.univ` | Тип множества надо указать или дать контекстом |
| Дополнение и разность | `MeasurableSet.compl`, `MeasurableSet.diff` | `hs.compl`, `hs.diff ht` |
| Счётное объединение / пересечение | `MeasurableSet.iUnion`, `MeasurableSet.iInter` | `[Encodable ι]`, `hs : ∀ i, MeasurableSet (s i)`; `... hs` (в библиотеке возможны более общие условия счётности) |
| Прообраз измеримого множества | `MeasurableSet.preimage` | `hs : MeasurableSet s`, `hf : Measurable f`; `hs.preimage hf` |
| Продолжение меры | `measure_eq_iInf` | `measure_eq_iInf s`; инфимум по измеримым надмножествам `s` |
| Субаддитивность | `measure_iUnion_le` | `s : ℕ → Set α`; `measure_iUnion_le s`; измеримость не требуется |
| Счётная аддитивность | `MeasureTheory.Measure.m_iUnion` | `hs : ∀ n, MeasurableSet (s n)`, `hd : Pairwise (Disjoint on s)`; `μ.m_iUnion hs hd` |
| Совмещение ae-условий | `Filter.Eventually.and` | `hP.and hQ`; также `filter_upwards [hP,hQ] with x hx hy` |

`∀ᵐ x ∂μ, P x` определительно равно `∀ᶠ x in ae μ, P x`. `=ᵐ[μ]` означает ae-равенство, не равенство функций.

## Интеграл Бохнера

| Утверждение | Точное имя | Условия / вызов |
|---|---|---|
| Линейность по сумме | `MeasureTheory.integral_add` | `hf : Integrable f μ`, `hg : Integrable g μ`; `integral_add hf hg` |
| Константа на множестве | `MeasureTheory.setIntegral_const` | `setIntegral_const c`; результат `(μ s).toReal • c`, конечность меры не нужна для этого тотального равенства |
| Бесконечность при `toReal` | `ENNReal.toReal_top` | `(⊤ : ℝ≥0∞).toReal = 0` |
| Ae-равные функции имеют равные интегралы | `MeasureTheory.integral_congr_ae` | `h : f =ᵐ[μ] g`; `integral_congr_ae h`; отдельная интегрируемость не требуется |
| Неинтегрируемый случай | `MeasureTheory.integral_undef` | `h : ¬ Integrable f μ`; `integral_undef h` |
| Интегрируемость по мажоранте нормы | `MeasureTheory.Integrable.mono'` | `hb : Integrable bound μ`, `hm : AEStronglyMeasurable f μ`, `h : ∀ᵐ x ∂μ, ‖f x‖ ≤ bound x`; `hb.mono' hm h` |

## Предельный переход

Пусть `F : ℕ → α → E`, `f : α → E`, `bound : α → ℝ`.

| Цель | Точное имя | Аргументы в порядке вызова |
|---|---|---|
| Ae-сильная измеримость предела | `aestronglyMeasurable_of_tendsto_ae` | `atTop`, затем `hm : ∀ n, AEStronglyMeasurable (F n) μ`, затем `hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))` |
| Сходимость интегралов | `MeasureTheory.tendsto_integral_of_dominated_convergence` | `bound`, `hm`, `hb : Integrable bound μ`, `hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x`, `hlim` |

Короткий вызов: `tendsto_integral_of_dominated_convergence bound hm hb hbound hlim`. Ни отдельная гипотеза интегрируемости предела, ни поэлементная интегрируемость `F n` не являются входами этой формулировки: нужную регулярность обеспечивает мажоранта. Она одна для всех `n`.

## Фубини и свёртка

| Цель | Точное имя | Условия и вызов |
|---|---|---|
| Интеграл на произведении | `MeasureTheory.integral_prod` | `f : α × β → E`, `hf : Integrable f (μ.prod ν)`; при `SigmaFinite` обеих мер `integral_prod f hf` |
| Перестановка порядка | `MeasureTheory.integral_integral_swap` | `f : α → β → E`, `hf : Integrable (Function.uncurry f) (μ.prod ν)`; `integral_integral_swap hf` |
| Обычная свёртка | `MeasureTheory.convolution` | `f g : ℝ → ℝ`; `(f ⋆ g) x = ∫ t, f t * g (x-t)` доказывается `rfl` |
| Общая свёртка | `MeasureTheory.convolution` | `L : E →L[ℝ] F →L[ℝ] G`, мера `ν` на типе `H` с `[Sub H]`; `(f ⋆[L, ν] g) x = ∫ t, L (f t) (g (x-t)) ∂ν` доказывается `rfl` |

Для общей свёртки нужны нормированные пространства и вещественная структура на результирующем пространстве для интеграла. Курс использует билинейность над `ℝ`; источник допускает общее нормированное поле. Для Фубини текущая библиотека допускает `SFinite`; `SigmaFinite` — достаточная специализация курса. Раскрытие свёртки не является доказательством интегрируемости.

## Замена переменной

Контекст: конечномерное нормированное вещественное `E`, `[MeasurableSpace E] [BorelSpace E]`, `μ : Measure E`, `[μ.IsAddHaarMeasure]`, банахово `F`. Пусть `s : Set E`, `f : E → E`, `fprime : E → E →L[ℝ] E`, `g : E → F`.

| Цель / роль | Точное имя | Условия и вызов |
|---|---|---|
| Определитель оператора | `ContinuousLinearMap.det` | `(fprime x).det : ℝ` |
| Замена переменной | `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul` | `hs : MeasurableSet s`, `hf : ∀ x ∈ s, HasFDerivWithinAt f (fprime x) s x`, `hi : InjOn f s`; вызов `... μ hs hf hi g` |
| Перейти к производной на $s$ | `HasFDerivAt.hasFDerivWithinAt` | `(hf x).hasFDerivWithinAt` при обычной производной в `x` |
| Заменить выражение под интегралом по $s$ | `MeasureTheory.setIntegral_congr_fun` | `hs : MeasurableSet s`, затем доказательство `∀ x ∈ s, u x = v x`; `setIntegral_congr_fun hs h` |

Результат формулы: `(∫ y in f '' s, g y ∂μ) = ∫ x in s, |(fprime x).det| • g (f x) ∂μ`. Эта версия не просит отдельные предположения `Integrable`; это точное тотальное равенство в принятой конструкции интеграла. Не добавляй ненужные условия к вызову и не считай из-за этого любой исходный классический интеграл конечным.
