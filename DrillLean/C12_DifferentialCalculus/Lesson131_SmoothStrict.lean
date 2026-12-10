import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.C12_DifferentialCalculus.Lesson131

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-!
Урок 131. Гладкость и строгая производная

Цель: получить строгую производную из непрерывной дифференцируемости.
Перед началом: №130; натуральные числа с добавленным верхним элементом; порядок 1 ≤ n.

ContDiff ℝ n f — свойство гладкости функции f : E → F.
При конечном натуральном n оно выражает существование непрерывных
производных до порядка n включительно. В Lean общий параметр n имеет тип
WithTop ℕ∞. Тип ℕ∞ уже добавляет к натуральным бесконечный порядок,
а внешний WithTop добавляет ещё один верхний элемент для аналитического
порядка. Поэтому важно учитывать тип, в котором написан символ ⊤.

iteratedFDeriv ℝ m f x — объект, представляющий производную порядка m
в точке x. Здесь m : ℕ, а тип результата E[×m]→L[ℝ] F обозначает
непрерывное отображение от m векторов E, линейное по каждому аргументу
отдельно. Например, при m = 2 это билинейное отображение.
Само наличие выражения iteratedFDeriv ещё не утверждает гладкость f:
сведения о существовании и непрерывности производных задаются гипотезами.

Теорема contDiff_iff_continuous_differentiable описывает гладкость
для n : ℕ∞ через свойства функций x ↦ iteratedFDeriv ℝ m f x:
при m ≤ n нужна непрерывность, при m < n — дифференцируемость.
Ограничения на m входят в утверждение и не должны теряться при чтении.

HasStrictFDerivAt f L x — свойство строгой производной. Оно контролирует
остаток f y - f z - L (y-z), когда обе точки y и z приближаются к x.
Обычная HasFDerivAt фиксирует одну из них в x. Поэтому из строгой
производной получается обычная; обратный переход требует дополнительных
условий. Непрерывная дифференцируемость около x даёт нужный переход
в теореме ContDiffAt.hasStrictFDerivAt, если порядок отличен от нуля.

HasFDerivWithinAt f L s x ограничивает рассматриваемые аргументы множеством s.
Если производная уже дана без такого ограничения, её можно использовать
и на s. Это изменение области подхода, а не построение нового оператора L.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

-- iteratedFDeriv — определение оператора. После ℝ, m и f остаётся функция
-- точки x; после передачи x получаем сам m-линейный оператор.
#check iteratedFDeriv
-- Эта эквивалентность имеет параметр n : ℕ∞, включаемый в WithTop ℕ∞.
-- Справа два условия на все натуральные m с разными ограничениями ≤ и <.
#check contDiff_iff_continuous_differentiable
-- ContDiff.differentiable требует доказательство гладкости и n ≠ 0;
-- одной непрерывности (порядок 0) для заключения недостаточно.
#check ContDiff.differentiable
-- ContDiffAt.hasStrictFDerivAt принимает локальную гладкость и n ≠ 0.
-- Производной в заключении служит fderiv ℝ f x; здесь используется поле ℝ.
#check ContDiffAt.hasStrictFDerivAt
-- HasFDerivAt.hasFDerivWithinAt ограничивает имеющееся утверждение множеством s.
#check HasFDerivAt.hasFDerivWithinAt

-- Справа ожидается объект типа E[×m]→L[ℝ] F, а не доказательство утверждения.
-- Применение определения iteratedFDeriv к четырём аргументам даёт этот объект.
example (m : ℕ) (f : E → F) (x : E) : E[×m]→L[ℝ] F :=
  iteratedFDeriv ℝ m f x

-- h уже доказывает строгую производную с оператором L в x.
-- h.hasFDerivAt использует теорему об ослаблении этого условия;
-- результат доказывает обычную производную той же функции, с тем же L и в той же x.
example {f : E → F} {L : E →L[ℝ] F} {x : E}
    (h : HasStrictFDerivAt f L x) : HasFDerivAt f L x := h.hasFDerivAt

/- 1. smooth_continuous

Параметры и условия:
  {f : E → F} {n : WithTop ℕ∞} (h : ContDiff ℝ n f)
Цель:
  Continuous f

-/
-- Моё прочтение:
-- Здесь напиши theorem smooth_continuous и доказательство.

/- 2. smooth_differentiable

Параметры и условия:
  {f : E → F} {n : WithTop ℕ∞} (h : ContDiff ℝ n f) (hn : 1 ≤ n)
Цель:
  Differentiable ℝ f

-/
-- Моё прочтение:
-- Здесь напиши theorem smooth_differentiable и доказательство.

/- 3. smooth_strict

Параметры и условия:
  {f : E → F} {n : WithTop ℕ∞} {x : E} (h : ContDiffAt ℝ n f x) (hn : 1 ≤ n)
Цель:
  HasStrictFDerivAt f (fderiv ℝ f x) x

-/
-- Моё прочтение:
-- Здесь напиши theorem smooth_strict и доказательство.

/- 4. strict_within

Параметры и условия:
  {f : E → F} {L : E →L[ℝ] F} {x : E} (h : HasStrictFDerivAt f L x) (s : Set E)
Цель:
  HasFDerivWithinAt f L s x

-/
-- Моё прочтение:
-- Здесь напиши theorem strict_within и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Какая производная нужна для локального обращения?
Почему ContDiff порядка 0 не даёт Differentiable?
-/

end DrillLean.C12_DifferentialCalculus.Lesson131
