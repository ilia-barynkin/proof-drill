import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.C12_DifferentialCalculus.Lesson132

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [CompleteSpace E]

/-!
Урок 132. Локальная обратная функция

Цель: собрать существование локальной обратной и формулу её производной.
Перед началом: №131; E ≃L[ℝ] F; полнота E; eventually и объединение условий фильтра.

Пусть f : E → F и a : E. В условии производная задаётся не просто
оператором, а L : E ≃L[ℝ] F — непрерывным линейным изоморфизмом.
Эта структура включает обратное отображение и его непрерывность.
Запись (L : E →L[ℝ] F) забывает данные об обратном и оставляет
непрерывный линейный оператор, который нужен в утверждении о производной.

Пусть h : HasStrictFDerivAt f (L : E →L[ℝ] F) a — доказательство
строгой производной. При полноте E определение h.localInverse f L a
строит функцию F → E. Её можно применить к любому элементу F,
но свойства обратной гарантированы только около f a и a.
Функция, доказательство h и линейный изоморфизм L — разные объекты.

Для краткости назовём полученную функцию g. Равенство g (f x) = x
гарантируется для x достаточно близких к a; равенство f (g y) = y —
для y достаточно близких к f a. В Lean эти две локальности выражаются
фильтрами 𝓝 a и 𝓝 (f a). Запись ∀ᶠ x in 𝓝 a, P x означает выполнение
P в некоторой окрестности a, а не для всех x пространства E.

Два готовых примера берут свойства обратной непосредственно в точке f a:
значение равно a, и функция непрерывна в f a. Для этих фактов уже есть
теоремы о построенной функции, поэтому повторять её конструкцию не требуется.
В заданиях применяется готовая теорема об обратной функции; её аналитическое
доказательство здесь не восстанавливается.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

-- localInverse — определение функции, зависящее от f, L, a и доказательства h.
-- Результат имеет тип F → E. Запись с точкой передаёт h в нужный аргумент.
#check HasStrictFDerivAt.localInverse
-- eventually_left_inverse даёт g (f x) = x в окрестности a.
#check HasStrictFDerivAt.eventually_left_inverse
-- eventually_right_inverse даёт f (g y) = y в окрестности f a.
#check HasStrictFDerivAt.eventually_right_inverse
-- to_localInverse доказывает строгую производную g в f a.
-- Её оператор — L.symm, рассматриваемый как непрерывное линейное отображение.
#check HasStrictFDerivAt.to_localInverse

-- Дано h со всеми условиями теоремы. Цель касается значения построенной
-- обратной в образе исходной точки. h.localInverse_apply_image — доказательство
-- именно этого равенства, поэтому возвращаем его как терм требуемого типа.
example {f : E → F} {L : E ≃L[ℝ] F} {a : E}
    (h : HasStrictFDerivAt f (L : E →L[ℝ] F) a) :
    h.localInverse f L a (f a) = a := h.localInverse_apply_image

-- Здесь цель — утверждение ContinuousAt, а не значение функции.
-- h.localInverse_continuousAt подтверждает непрерывность той же обратной
-- в точке f a; неявные параметры берутся из типа h и текущей цели.
example {f : E → F} {L : E ≃L[ℝ] F} {a : E}
    (h : HasStrictFDerivAt f (L : E →L[ℝ] F) a) :
    ContinuousAt (h.localInverse f L a) (f a) := h.localInverse_continuousAt

/- 1. left_inverse_near

Параметры и условия:
  {f : E → F} {L : E ≃L[ℝ] F} {a : E} (h : HasStrictFDerivAt f (L : E →L[ℝ] F) a)
Цель:
  ∀ᶠ x in 𝓝 a, h.localInverse f L a (f x) = x

-/
-- Моё прочтение:
-- Здесь напиши theorem left_inverse_near и доказательство.

/- 2. right_inverse_near

Параметры и условия:
  {f : E → F} {L : E ≃L[ℝ] F} {a : E} (h : HasStrictFDerivAt f (L : E →L[ℝ] F) a)
Цель:
  ∀ᶠ y in 𝓝 (f a), f (h.localInverse f L a y) = y

-/
-- Моё прочтение:
-- Здесь напиши theorem right_inverse_near и доказательство.

/- 3. inverse_derivative

Параметры и условия:
  {f : E → F} {L : E ≃L[ℝ] F} {a : E} (h : HasStrictFDerivAt f (L : E →L[ℝ] F) a)
Цель:
  HasStrictFDerivAt (h.localInverse f L a) (L.symm : F →L[ℝ] E) (f a)

-/
-- Моё прочтение:
-- Здесь напиши theorem inverse_derivative и доказательство.

/- 4. local_inverse_package

Параметры и условия:
  {f : E → F} {L : E ≃L[ℝ] F} {a : E} (h : HasStrictFDerivAt f (L : E →L[ℝ] F) a)
Цель:
  ∃ g : F → E, (∀ᶠ x in 𝓝 a, g (f x) = x) ∧ (∀ᶠ y in 𝓝 (f a), f (g y) = y) ∧ HasStrictFDerivAt g (L.symm : F →L[ℝ] E) (f a)
Синтез: разрешено использовать три предыдущих результата.
-/
-- Моё прочтение:
-- Здесь напиши theorem local_inverse_package и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Где живут исходная точка a и точка f a?
Через две недели сформулируй local_inverse_package по-русски со всеми условиями.
-/

end DrillLean.C12_DifferentialCalculus.Lesson132
