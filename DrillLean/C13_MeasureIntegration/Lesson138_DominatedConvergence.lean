import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.C13_MeasureIntegration.Lesson138

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-!
Урок 138. Предел под знаком интеграла

Цель: собрать условия теоремы Лебега о мажорируемой сходимости.
Перед началом: №137; последовательности и Tendsto atTop (𝓝 ...); ae; AEStronglyMeasurable.

Пусть F : ℕ → α → E — последовательность функций. Для фиксированного n
получаем функцию F n : α → E, а при фиксированном x — последовательность
n ↦ F n x в пространстве E. Функция f : α → E обозначает её предполагаемый
предел. Эти два вида фиксации аргументов играют разные роли в условиях.

Поточечная сходимость почти всюду записывается
∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)).
Фильтр atTop на ℕ означает достаточно большие номера, а 𝓝 (f x) —
приближение значений к f x. Исключения допускаются по переменной x
на множестве меры ноль; равномерной сходимости по x эта запись не требует.

Для переноса предела под знак интеграла нужна одна функция bound : α → ℝ,
которая интегрируема и ограничивает ‖F n x‖ почти всюду для каждого n.
Она может зависеть от x, но не от n. Если для каждого номера подобрать
свою несогласованную оценку, это будет другое, более слабое условие.
Также требуется AEStronglyMeasurable (F n) μ для каждого номера:
измеримость с точностью до множества меры ноль в смысле урока 137.

Заключение теоремы — сходимость последовательности интегралов в E
к интегралу f. Это уже предел по n, а не утверждение о каждой точке x.
Первый пример разбирает отдельный инструмент получения Integrable
из измеримости и оценки нормы; второй напоминает предел постоянной
последовательности. Полное доказательство теоремы Лебега здесь не восстанавливается.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

-- Integrable.mono' принимает интегрируемость вещественной верхней оценки,
-- AEStronglyMeasurable оцениваемой функции и ae-неравенство для её нормы.
-- Результат — Integrable этой функции. Апостроф ' является частью имени.
#check MeasureTheory.Integrable.mono'
-- aestronglyMeasurable_of_tendsto_ae передаёт ae-сильную измеримость
-- пределу семейства при ae-сходимости. В общем типе указаны требования
-- к фильтру индексов; фильтр atTop на ℕ этим требованиям удовлетворяет.
#check aestronglyMeasurable_of_tendsto_ae
-- Теорема о пределе интегралов принимает bound и четыре доказательства:
-- измеримость членов, интегрируемость bound, общую оценку и ae-сходимость.
-- Она возвращает Tendsto для последовательности интегралов.
#check MeasureTheory.tendsto_integral_of_dominated_convergence

-- hb относится к bound : α → ℝ, а цель — Integrable f μ для f : α → E.
-- hb.mono' использует hm для измеримости f и h для оценки её нормы.
-- После этих двух аргументов все условия леммы выполнены и тип результата
-- совпадает с целью. Интегрируемость f заранее не предполагалась.
example {f : α → E} {bound : α → ℝ} (hb : Integrable bound μ)
    (hm : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ bound x) :
    Integrable f μ := hb.mono' hm h

-- x фиксирован, поэтому f x — одно значение E. Аргумент _n нигде не
-- используется в теле функции: последовательность постоянна.
-- tendsto_const_nhds доказывает её сходимость к этому же значению f x.
example (f : α → E) (x : α) : Tendsto (fun _n : ℕ ↦ f x) atTop (𝓝 (f x)) :=
  tendsto_const_nhds

/- 1. each_term_integrable

Параметры и условия:
  {F : ℕ → α → E} (bound : α → ℝ) (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hb : Integrable bound μ) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x)
Цель:
  ∀ n, Integrable (F n) μ

-/
-- Моё прочтение:
-- Здесь напиши theorem each_term_integrable и доказательство.

/- 2. limit_ae_measurable

Параметры и условия:
  {F : ℕ → α → E} {f : α → E} (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (f x)))
Цель:
  AEStronglyMeasurable f μ

-/
-- Моё прочтение:
-- Здесь напиши theorem limit_ae_measurable и доказательство.

/- 3. integrals_converge

Параметры и условия:
  {F : ℕ → α → E} {f : α → E} (bound : α → ℝ) (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hb : Integrable bound μ) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (f x)))
Цель:
  Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ))

-/
-- Моё прочтение:
-- Здесь напиши theorem integrals_converge и доказательство.

/- 4. integrals_to_zero

Параметры и условия:
  {F : ℕ → α → E} (bound : α → ℝ) (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hb : Integrable bound μ) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (0 : E)))
Цель:
  Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 (0 : E))
Можно использовать integrals_converge.
-/
-- Моё прочтение:
-- Здесь напиши theorem integrals_to_zero и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Какие две гипотезы имеют форму почти всюду?
Почему свойство ∀ n, Integrable (F n) μ само по себе недостаточно?
-/

end DrillLean.C13_MeasureIntegration.Lesson138
