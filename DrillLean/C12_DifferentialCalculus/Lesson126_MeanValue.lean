import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.C12_DifferentialCalculus.Lesson126


/-!
Урок 126. Ролль и теорема о среднем

Цель: оценить приращение функции через верхнюю границу производной.
Перед началом: №125; Icc, Ioo; непрерывность на отрезке; DifferentiableOn; nlinarith.

Пусть f : ℝ → ℝ и a : ℝ. IsLocalMin f a — утверждение, что достаточно
близкие к a аргументы имеют значения не меньше f a. Если дано
h : IsLocalMin f a, имя h обозначает доказательство этого свойства.
Теорема IsLocalMin.deriv_eq_zero связывает локальный минимум с deriv.
Её заключение deriv f a = 0 следует понимать с учётом соглашения урока 125:
deriv возвращает 0 и в точке, где производная не существует.

Это же различие важно для библиотечной формы теоремы Ролля.
При a < b, непрерывности на Icc a b = [a,b] и равных значениях на концах
exists_deriv_eq_zero даёт точку c ∈ Ioo a b = (a,b) с deriv f c = 0.
У этой формулировки нет гипотезы дифференцируемости. Из её заключения нельзя
дополнительно вывести, что в найденной точке существует обычная производная.

В теореме о среднем exists_deriv_eq_slope условия другие:
к непрерывности на закрытом отрезке добавляется DifferentiableOn ℝ f (Ioo a b),
то есть дифференцируемость внутри открытого интервала. Найденная точка c
удовлетворяет deriv f c = (f b - f a) / (b - a). Справа стоит наклон секущей,
а слева — производная в одной внутренней точке. Условие a < b гарантирует,
что b-a положительно; второй пример выделяет этот арифметический факт.

Заключение ∃ c ∈ Ioo a b, ... содержит саму точку, доказательство того,
что она внутри интервала, и доказательство равенства. Свидетель существования
— точка c, а не весь набор этих данных.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

-- Принимает h : IsLocalMin f a; результат — доказательство deriv f a = 0.
#check IsLocalMin.deriv_eq_zero
-- Явные аргументы: a < b, непрерывность f на Icc a b, равенство f a = f b.
-- Результат содержит внутреннюю точку с нулевым значением deriv.
#check exists_deriv_eq_zero
-- Сначала передаётся f, затем a < b, непрерывность на Icc и
-- дифференцируемость на Ioo. Заключение — существование точки с нужным наклоном.
#check exists_deriv_eq_slope

example {f : ℝ → ℝ} {a : ℝ} (h : IsLocalMin f a) : deriv f a = 0 := by
  -- h — ровно предположение, которое принимает IsLocalMin.deriv_eq_zero.
  -- Запись с точкой передаёт h этой теореме; результат имеет тип цели.
  exact h.deriv_eq_zero

-- Дано h : a < b. Вычитание a с обеих сторон даёт 0 < b-a.
-- linarith проверяет этот вывод в линейной арифметике; здесь нет шага анализа.
example {a b : ℝ} (h : a < b) : 0 < b - a := by linarith

/- 1. rolle_point

Параметры и условия:
  {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b)) (heq : f a = f b)
Цель:
  ∃ c ∈ Ioo a b, deriv f c = 0

-/
-- Моё прочтение:
-- Здесь напиши theorem rolle_point и доказательство.

/- 2. mean_value_point

Параметры и условия:
  (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
Цель:
  ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a)

-/
-- Моё прочтение:
-- Здесь напиши theorem mean_value_point и доказательство.

/- 3. zero_derivative_endpoints

Параметры и условия:
  (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b)) (hz : ∀ x ∈ Ioo a b, deriv f x = 0)
Цель:
  f b = f a
Можно использовать mean_value_point.
-/
-- Моё прочтение:
-- Здесь напиши theorem zero_derivative_endpoints и доказательство.

/- 4. increment_upper_bound

Параметры и условия:
  (f : ℝ → ℝ) {a b M : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b)) (hM : ∀ x ∈ Ioo a b, deriv f x ≤ M)
Цель:
  f b - f a ≤ M * (b - a)
Синтез: можно использовать mean_value_point.
-/
-- Моё прочтение:
-- Здесь напиши theorem increment_upper_bound и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Почему условия двух теорем различаются?
Вспомни без примера: где требуется a < b?
-/

end DrillLean.C12_DifferentialCalculus.Lesson126
