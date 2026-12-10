import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.C13_MeasureIntegration.Lesson140

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-!
Урок 140. Замена переменной и якобиан

Цель: получить формулу замены переменной и её случай с единичным якобианом.
Перед началом: №129–132 и №137–139; определитель линейного эндоморфизма; конечномерность; InjOn.

Тип E задаёт конечномерное нормированное вещественное пространство.
[BorelSpace E] утверждает, что выбранная измеримая структура порождена
открытыми множествами. Условие [μ.IsAddHaarMeasure] указывает, что μ —
аддитивная мера Хаара, в частности согласованная с переносами пространства.
Это условия на пространство и меру, а не предположения о конкретной функции.

Пусть f : E → E меняет переменную интегрирования. Для каждой x задан
оператор fprime x : E →L[ℝ] E. Утверждение о производной связывает
этот оператор с f; само объявление fprime ещё не доказывает такую связь.
Число (fprime x).det : ℝ — определитель линейного оператора.
Его модуль |(fprime x).det| выступает множителем изменения объёма:
отрицательная ориентация учитывается через модуль, а не через знак интеграла.

Теорема ниже сравнивает интеграл функции g : E → F по образу f '' s
с интегралом по исходному s. Подынтегральное значение справа — g (f x),
умноженное на модуль определителя через скалярное действие •.
Здесь функция f меняет точки пространства, а g задаёт интегрируемые значения;
их роли различаются даже при совпадении типов пространств.

В условиях нужны измеримость s, производная f внутри s в каждой его точке
и InjOn f s — инъективность при сравнении двух элементов именно s.
Производная на всём пространстве является достаточной для условия внутри s,
что показывает второй готовый пример. В указанной библиотечной формулировке
нет отдельной гипотезы Integrable: она использует общие соглашения интеграла.
Из одного равенства интегралов нельзя дополнительно заключать интегрируемость.
Аналитическое доказательство формулы здесь не восстанавливается.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

-- ContinuousLinearMap.det — определение числа, а не утверждение о производной.
-- Оператор должен быть эндоморфизмом: источник и пространство значений совпадают.
#check ContinuousLinearMap.det
-- Теорема принимает μ, измеримость s, производные внутри s,
-- инъективность на s и функцию g; результат — равенство двух интегралов.
#check MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
-- HasFDerivAt.hasFDerivWithinAt сохраняет функцию, оператор и точку,
-- ограничивая множество аргументов, по которым проверяется приближение.
#check HasFDerivAt.hasFDerivWithinAt
-- setIntegral_congr_fun принимает MeasurableSet s и EqOn f g s,
-- то есть равенство значений двух функций для каждого x ∈ s.
-- Заключение — равенство их интегралов по s с одной и той же мерой.
#check MeasureTheory.setIntegral_congr_fun

-- Это числовой факт о модуле: знак -1 исчезает при взятии абсолютного значения.
-- norm_num проверяет арифметику конкретных чисел; данных о функции здесь нет.
example : |(-1 : ℝ)| = 1 := by norm_num

-- s — произвольное множество, h доказывает производную f без ограничения на s.
-- h.hasFDerivWithinAt даёт более слабое утверждение на s; неявное s
-- восстанавливается из ожидаемого типа результата справа от двоеточия.
example {f : E → E} {L : E →L[ℝ] E} {x : E} (s : Set E)
    (h : HasFDerivAt f L x) : HasFDerivWithinAt f L s x :=
  h.hasFDerivWithinAt

/- 1. change_variables

Параметры и условия:
  {s : Set E} {f : E → E} {fprime : E → E →L[ℝ] E} (hs : MeasurableSet s) (hf : ∀ x ∈ s, HasFDerivWithinAt f (fprime x) s x) (hi : InjOn f s) (g : E → F)
Цель:
  (∫ y in f '' s, g y ∂μ) = ∫ x in s, |(fprime x).det| • g (f x) ∂μ

-/
-- Моё прочтение:
-- Здесь напиши theorem change_variables и доказательство.

/- 2. unit_jacobian

Параметры и условия:
  {s : Set E} {f : E → E} {fprime : E → E →L[ℝ] E} (hs : MeasurableSet s) (hf : ∀ x ∈ s, HasFDerivWithinAt f (fprime x) s x) (hi : InjOn f s) (hdet : ∀ x ∈ s, |(fprime x).det| = 1) (g : E → F)
Цель:
  (∫ y in f '' s, g y ∂μ) = ∫ x in s, g (f x) ∂μ
Можно использовать change_variables.
-/
-- Моё прочтение:
-- Здесь напиши theorem unit_jacobian и доказательство.

/- 3. negative_unit_jacobian

Параметры и условия:
  {s : Set E} {f : E → E} {fprime : E → E →L[ℝ] E} (hs : MeasurableSet s) (hf : ∀ x ∈ s, HasFDerivWithinAt f (fprime x) s x) (hi : InjOn f s) (hdet : ∀ x ∈ s, (fprime x).det = -1) (g : E → F)
Цель:
  (∫ y in f '' s, g y ∂μ) = ∫ x in s, g (f x) ∂μ
Проверь роль абсолютного значения при смене ориентации.
-/
-- Моё прочтение:
-- Здесь напиши theorem negative_unit_jacobian и доказательство.

/- 4. global_derivative_substitution

Параметры и условия:
  {s : Set E} {f : E → E} {fprime : E → E →L[ℝ] E} (hs : MeasurableSet s) (hf : ∀ x, HasFDerivAt f (fprime x) x) (hi : InjOn f s) (g : E → F)
Цель:
  (∫ y in f '' s, g y ∂μ) = ∫ x in s, |(fprime x).det| • g (f x) ∂μ
Синтез: адаптируй обычную производную к области интегрирования.
-/
-- Моё прочтение:
-- Здесь напиши theorem global_derivative_substitution и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Почему здесь |det|, а не det? Где нужна инъективность?
Через две недели сравни условия этой теоремы и local_inverse_package из №132.
-/

end DrillLean.C13_MeasureIntegration.Lesson140
