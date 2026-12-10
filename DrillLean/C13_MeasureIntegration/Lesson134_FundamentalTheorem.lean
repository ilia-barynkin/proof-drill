import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.C13_MeasureIntegration.Lesson134


/-!
Урок 134. Две части основной теоремы анализа

Цель: проверить, что интегрирование и дифференцирование обращают друг друга.
Перед началом: №125 и №133; разница между HasDerivAt и deriv; IntervalIntegrable.

Первая часть основной теоремы анализа начинает с подынтегральной функции
f : ℝ → ℝ. Зафиксируем нижнюю границу a и введём функцию переменной u:
F u = ∫ x in a..u, f x. Здесь x — переменная интегрирования, а u меняет
верхнюю границу. При непрерывности f производная F в точке b равна f b.
Библиотечная форма ниже даёт более сильное утверждение HasStrictDerivAt.

В её типе есть три отдельных предположения: интегрируемость от a до b,
локальная сильная измеримость около b и непрерывность в b.
StronglyMeasurableAtFilter f (𝓝 b) volume — локальное условие: на некоторой
окрестности b функция должна быть сильно измеримой с точностью до множества
меры ноль. Это допускает замену почти всюду равной функцией, представимой
пределом простых измеримых функций. Для непрерывной функции ℝ → ℝ
нужное свойство даёт библиотечная лемма.
В первом примере все три предположения получаются из одного данного hf,
но передаются теореме по отдельности, потому что имеют разные типы.

Вторая часть начинает с функции f и заданного значения её производной
fprime x в каждой точке отрезка [[a,b]]. Если fprime интегрируема между
границами, интеграл fprime равен приращению f b - f a. Здесь fprime —
отдельная функция; её связь с f задаётся доказательством HasDerivAt
в каждой нужной точке. Само имя переменной этой связи не создаёт.

Обе части применяются как готовые теоремы. Учебная задача — распознать
их условия и соответствие аргументов, а не восстанавливать доказательство
через разбиения отрезка.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

-- integral_hasStrictDerivAt_right получает три доказательства и даёт
-- HasStrictDerivAt (fun u ↦ ∫ x in a..u, f x) (f b) b.
-- Слово right в имени относится к переменной верхней границе.
#check intervalIntegral.integral_hasStrictDerivAt_right
-- integral_eq_sub_of_hasDerivAt получает производную во всех точках [[a,b]]
-- и интегрируемость функции значений производной; результат — равенство интеграла
-- приращению исходной функции на концах.
#check intervalIntegral.integral_eq_sub_of_hasDerivAt
-- Continuous.stronglyMeasurableAtFilter принимает hf, меру и фильтр;
-- в нашем случае они уточняются до volume и 𝓝 b.
#check Continuous.stronglyMeasurableAtFilter

example (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    HasStrictDerivAt (fun u ↦ ∫ x in a..u, f x) (f b) b := by
  -- Цель имеет форму заключения integral_hasStrictDerivAt_right.
  -- hf.intervalIntegrable a b даёт интегрируемость между данными границами.
  -- hf.stronglyMeasurableAtFilter _ _ даёт локальную измеримость:
  -- два _ Lean восстанавливает как volume и 𝓝 b по ожидаемому типу аргумента.
  -- hf.continuousAt даёт ContinuousAt f b. После трёх аргументов теорема
  -- возвращает доказательство всей цели, которое передаётся через exact.
  exact intervalIntegral.integral_hasStrictDerivAt_right
    (hf.intervalIntegrable a b) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

example (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  -- Это напоминание о записи производной: y — аргумент функции, x — точка.
  -- hasDerivAt_pow 2 x даёт значение ↑2 * x^(2-1); simpa упрощает его до 2*x.
  simpa using hasDerivAt_pow 2 x

/- 1. primitive_has_derivative

Параметры и условия:
  (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ)
Цель:
  HasDerivAt (fun u ↦ ∫ x in a..u, f x) (f b) b

-/
-- Моё прочтение:
-- Здесь напиши theorem primitive_has_derivative и доказательство.

/- 2. primitive_deriv

Параметры и условия:
  (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ)
Цель:
  deriv (fun u ↦ ∫ x in a..u, f x) b = f b
Можно использовать primitive_has_derivative.
-/
-- Моё прочтение:
-- Здесь напиши theorem primitive_deriv и доказательство.

/- 3. integrate_derivative

Параметры и условия:
  {f fprime : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ [[a, b]], HasDerivAt f (fprime x) x) (hi : IntervalIntegrable fprime volume a b)
Цель:
  (∫ x in a..b, fprime x) = f b - f a

-/
-- Моё прочтение:
-- Здесь напиши theorem integrate_derivative и доказательство.

/- 4. integrate_twice_identity

Параметры и условия:
  (a b : ℝ)
Цель:
  (∫ x in a..b, 2 * x) = b ^ 2 - a ^ 2
Синтез: применить вторую часть к первообразной x ↦ x^2.
-/
-- Моё прочтение:
-- Здесь напиши theorem integrate_twice_identity и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Какое условие относится к первообразной, какое — к её производной?
Через три дня восстанови sin_of_cube (№125) и primitive_deriv.
-/

end DrillLean.C13_MeasureIntegration.Lesson134
