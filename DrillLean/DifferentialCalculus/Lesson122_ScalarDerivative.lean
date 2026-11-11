import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.DifferentialCalculus.Lesson122


/-!
Урок 122. Производная как утверждение и функция

Цель: получить производную композиции и различать HasDerivAt, DifferentiableAt и deriv.
Перед началом: пределы функций; ℝ; степени и композиция; в Lean — применение леммы и simpa.

HasDerivAt f a x утверждает, что производная f в x равна a.
DifferentiableAt ℝ f x не задаёт её значение. deriv f x определена всегда;
в недифференцируемой точке это 0. Из deriv f x = 0 нельзя восстановить
дифференцируемость. В hf.comp x hg внешний множитель относится к f в g x.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check Real.hasDerivAt_sin
#check hasDerivAt_pow
#check HasDerivAt.pow
#check HasDerivAt.comp
#check HasDerivAt.deriv
#check deriv_zero_of_not_differentiableAt

example : HasDerivAt Real.sin 1 0 := by
  simpa using Real.hasDerivAt_sin 0

example (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

-- Конкретный контрпример: нулевая deriv не гарантирует дифференцируемость.
example : deriv (abs : ℝ → ℝ) 0 = 0 ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  exact ⟨deriv_zero_of_not_differentiableAt not_differentiableAt_abs_zero,
    not_differentiableAt_abs_zero⟩

/- 1. cube_derivative

Параметры и условия:
  (x : ℝ)
Цель:
  HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x

-/
-- Моё прочтение:
-- Здесь напиши theorem cube_derivative и доказательство.

/- 2. derivative_value

Параметры и условия:
  {f : ℝ → ℝ} {x a : ℝ} (h : HasDerivAt f a x)
Цель:
  DifferentiableAt ℝ f x ∧ deriv f x = a

-/
-- Моё прочтение:
-- Здесь напиши theorem derivative_value и доказательство.

/- 3. default_zero

Параметры и условия:
  {f : ℝ → ℝ} {x : ℝ} (h : ¬ DifferentiableAt ℝ f x)
Цель:
  deriv f x = 0
Поясни, почему обратное утверждение неверно: достаточно постоянной функции.
-/
-- Моё прочтение:
-- Здесь напиши theorem default_zero и доказательство.

/- 4. sin_of_cube

Параметры и условия:
  (x : ℝ)
Цель:
  HasDerivAt (fun y : ℝ ↦ Real.sin (y ^ 3)) (Real.cos (x ^ 3) * (3 * x ^ 2)) x
Можно использовать cube_derivative.
-/
-- Моё прочтение:
-- Здесь напиши theorem sin_of_cube и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Что стоит на втором и третьем местах в HasDerivAt?
Назови две разные причины равенства deriv f x = 0.
-/

end DrillLean.DifferentialCalculus.Lesson122
