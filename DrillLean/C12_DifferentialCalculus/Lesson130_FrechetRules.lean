import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.C12_DifferentialCalculus.Lesson130

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-!
Урок 130. Цепное правило для операторов

Цель: вычислить производную композиции между нормированными пространствами.
Перед началом: №129; композиция линейных операторов S.comp T; произведение типов F × G.

Пусть f : E → F — функция между нормированными пространствами, x : E,
а L : E →L[ℝ] F — непрерывный линейный оператор. HasFDerivAt f L x
утверждает, что L описывает линейное приращение f в x. Поэтому правила
дифференцирования теперь производят операторы соответствующих типов.

Для композиции нужны ещё g : F → G и M : F →L[ℝ] G.
При изменении аргумента f около x аргумент g изменяется около f x.
Следовательно, предположение о внешней функции должно относиться к f x.
Композиция производных сначала применяет L к приращению в E, затем M
к результату в F. Её записывают M.comp L : E →L[ℝ] G.
Порядок определяется типами и порядком действия функций.

Сумма функций E → F имеет тот же тип, а её линейное приближение получается
сложением двух операторов E →L[ℝ] F. Иная конструкция — функция
x ↦ (f x, g x), где обе функции имеют общий источник E, но разные пространства
значений F и G. Её значение — пара в F × G; производная собирается в оператор
L.prod M, который отправляет приращение v в пару (L v, M v).
В этой последней ситуации M имеет тип E →L[ℝ] G, а не F →L[ℝ] G,
как в композиции. Одно и то же имя буквы не отменяет различия типов.

В готовых примерах изучаются исходные операции над линейными отображениями.
Первый связывает доказательство HasFDerivAt с вычисляемой записью fderiv,
второй раскрывает действие композиции на одном векторе.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

-- HasFDerivAt.add принимает два доказательства производных функций
-- с общими источником, пространством значений и точкой; результат — их сумма.
#check HasFDerivAt.add
-- HasFDerivAt.comp получает точку x, производную g в f x и производную f в x.
-- Заключение относится к g ∘ f и композиции операторов в том же порядке.
#check HasFDerivAt.comp
-- HasFDerivAt.prodMk получает две производные в одной точке общего источника
-- и возвращает производную функции со значением-парой; оператор строится через prod.
#check HasFDerivAt.prodMk
-- ContinuousLinearMap.hasFDerivAt: производная непрерывного линейного
-- отображения в любой точке равна самому отображению.
#check ContinuousLinearMap.hasFDerivAt

-- L.hasFDerivAt даёт HasFDerivAt L L x. Следующее .fderiv использует
-- именно это доказательство и получает равенство выбранной производной с L.
-- Поэтому вся цепочка L.hasFDerivAt.fderiv имеет тип fderiv ℝ L x = L.
example (L : E →L[ℝ] F) (x : E) : fderiv ℝ L x = L :=
  L.hasFDerivAt.fderiv

-- M.comp L — оператор, а (M.comp L) x — его значение на векторе x.
-- По определению композиции это M (L x). rfl проверяет совпадение
-- после раскрытия определения; отдельная теорема о производных здесь не нужна.
example (L : E →L[ℝ] F) (M : F →L[ℝ] G) (x : E) :
    (M.comp L) x = M (L x) := rfl

/- 1. sum_derivative

Параметры и условия:
  {f g : E → F} {L M : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f L x) (hg : HasFDerivAt g M x)
Цель:
  HasFDerivAt (fun y ↦ f y + g y) (L + M) x

-/
-- Моё прочтение:
-- Здесь напиши theorem sum_derivative и доказательство.

/- 2. composition_derivative

Параметры и условия:
  {f : E → F} {g : F → G} {L : E →L[ℝ] F} {M : F →L[ℝ] G} {x : E} (hf : HasFDerivAt f L x) (hg : HasFDerivAt g M (f x))
Цель:
  HasFDerivAt (fun y ↦ g (f y)) (M.comp L) x

-/
-- Моё прочтение:
-- Здесь напиши theorem composition_derivative и доказательство.

/- 3. pair_derivative

Параметры и условия:
  {f : E → F} {g : E → G} {L : E →L[ℝ] F} {M : E →L[ℝ] G} {x : E} (hf : HasFDerivAt f L x) (hg : HasFDerivAt g M x)
Цель:
  HasFDerivAt (fun y ↦ (f y, g y)) (L.prod M) x

-/
-- Моё прочтение:
-- Здесь напиши theorem pair_derivative и доказательство.

/- 4. composition_fderiv

Параметры и условия:
  {f : E → F} {g : F → G} {L : E →L[ℝ] F} {M : F →L[ℝ] G} {x : E} (hf : HasFDerivAt f L x) (hg : HasFDerivAt g M (f x))
Цель:
  fderiv ℝ (fun y ↦ g (f y)) x = M.comp L
Можно использовать composition_derivative.
-/
-- Моё прочтение:
-- Здесь напиши theorem composition_fderiv и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Восстанови типы L и M и порядок их композиции.
Повтори sin_of_cube из №125 в скалярной записи.
-/

end DrillLean.C12_DifferentialCalculus.Lesson130
