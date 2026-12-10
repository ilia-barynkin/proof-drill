import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.C12_DifferentialCalculus.Lesson129

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-!
Урок 129. Малое o и линейное приближение

Цель: прочитать производную Фреше как оценку остатка малым o.
Перед началом: №127; фильтр 𝓝 x и eventually (∀ᶠ); базовые оценки нормы.

Фильтр l указывает, где требуется оценка функций: например, 𝓝 x описывает
поведение достаточно близко к точке x. Запись ∀ᶠ y in l, P y означает,
что условие P выполняется на множестве, принадлежащем фильтру l;
для 𝓝 x это выполнение в некоторой окрестности x.

IsBigOWith C l f g — определение свойства функций с заданной константой C.
Оно требует ∀ᶠ y in l, ‖f y‖ ≤ C * ‖g y‖. Здесь f и g могут иметь разные
пространства значений, поскольку сравниваются вещественные нормы их значений.
Имя IsBigOWith обозначает свойство, а h : IsBigOWith C l f g — его доказательство.

Запись f =O[l] g позволяет выбрать одну подходящую константу C.
Запись f =o[l] g требует такую оценку для каждой C > 0. Существенен порядок:
для каждой положительной C допускается своё множество, на котором оценка
выполняется. Не требуется одна окрестность, подходящая сразу всем C.
Это позволяет выразить, что f становится малым по сравнению с g,
не вводя деление на значения g, которые могут быть нулевыми.

Для f : E → F и L : E →L[ℝ] F утверждение HasFDerivAt f L x
выражает линейное приближение в точке x. Приращение аргумента — y-x,
линейно предсказанное приращение — L (y-x), остаток — f y - f x - L (y-x).
Теорема hasFDerivAt_iff_isLittleO связывает производную с тем, что этот
остаток есть малое o функции y ↦ y-x при y, стремящемся к x.
Здесь производная L является оператором, а не вектором f x.

Ещё одно свойство, f ~[l] g, называется асимптотической эквивалентностью.
В используемом определении это малость разности f-g относительно g.
Второй пример показывает именно раскрытие определения этого обозначения.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

-- isBigOWith_iff выражает оценку с заданной C через ∀ᶠ и неравенство норм.
#check Asymptotics.isBigOWith_iff
-- isBigO_iff_isBigOWith даёт существование C для оценки с большим O.
#check Asymptotics.isBigO_iff_isBigOWith
-- isLittleO_iff_forall_isBigOWith даёт оценку с любой C > 0.
-- Это эквивалентность утверждений, а не выбор одной фиксированной константы.
#check Asymptotics.isLittleO_iff_forall_isBigOWith
-- hasFDerivAt_iff_isLittleO сопоставляет HasFDerivAt и малость указанного остатка.
#check hasFDerivAt_iff_isLittleO
-- HasFDerivAt.fderiv принимает доказательство производной L и даёт
-- равенство fderiv ℝ f x = L. Слева — выбранный оператор, справа — данный L.
#check HasFDerivAt.fderiv

-- T — непрерывный линейный оператор. В первом аргументе HasFDerivAt
-- он используется как функция, во втором — как её линейная производная.
-- Линейность даёт точное приращение T(y-x), поэтому остаток равен нулю.
-- T.hasFDerivAt — готовое доказательство производной T в любой точке x.
example (T : E →L[ℝ] F) (x : E) : HasFDerivAt T T x := T.hasFDerivAt

-- В этом примере f и g имеют одно пространство значений F, так что f-g
-- определено поточечно. Левая часть по определению раскрывается в правую.
-- Iff.rfl доказывает эквивалентность совпадающих утверждений;
-- здесь не требуется отдельная оценка остатка или гипотеза о функциях.
example (f g : E → F) (l : Filter E) :
    f ~[l] g ↔ (f - g) =o[l] g := Iff.rfl

/- 1. bigO_from_bound

Параметры и условия:
  {C : ℝ} {l : Filter E} {f g : E → F} (h : ∀ᶠ x in l, ‖f x‖ ≤ C * ‖g x‖)
Цель:
  f =O[l] g

-/
-- Моё прочтение:
-- Здесь напиши theorem bigO_from_bound и доказательство.

/- 2. littleO_each_constant

Параметры и условия:
  {l : Filter E} {f g : E → F} (h : f =o[l] g) {C : ℝ} (hC : 0 < C)
Цель:
  ∀ᶠ x in l, ‖f x‖ ≤ C * ‖g x‖

-/
-- Моё прочтение:
-- Здесь напиши theorem littleO_each_constant и доказательство.

/- 3. derivative_from_remainder

Параметры и условия:
  (f : E → F) (L : E →L[ℝ] F) (x : E) (h : (fun y ↦ f y - f x - L (y - x)) =o[𝓝 x] (fun y ↦ y - x))
Цель:
  HasFDerivAt f L x

-/
-- Моё прочтение:
-- Здесь напиши theorem derivative_from_remainder и доказательство.

/- 4. recover_operator

Параметры и условия:
  (f : E → F) (L : E →L[ℝ] F) (x : E) (h : HasFDerivAt f L x)
Цель:
  DifferentiableAt ℝ f x ∧ fderiv ℝ f x = L

-/
-- Моё прочтение:
-- Здесь напиши theorem recover_operator и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Напиши порядок кванторов для большого O и малого o.
Почему остаток сравнивается с y-x, а не с y?
-/

end DrillLean.C12_DifferentialCalculus.Lesson129
