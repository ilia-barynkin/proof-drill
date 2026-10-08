import Mathlib
import DrillLean.Lesson15
open Filter
open scoped Topology Real Metric
open ContinuousPractice
set_option autoImplicit false

namespace ContinuousAlgebraPractice

-- 1. Аффинная функция

-- Сформулируй именованную теорему:

-- для любых `k c a : ℝ`

-- ```lean
-- x ↦ k * x + c
-- ```
-- непрерывна в точке `a`.

-- Здесь не надо снова делать ε–δ. Используй свой уже доказанный результат про `x ↦ k * x`, а затем библиотечный факт:

-- ```lean
-- ContinuousAt.add_const
-- ```

theorem continuous_affine_fun:
  ∀ k c a : ℝ, ContinuousAt (fun x: ℝ => k * x + c) a := by
  intro k c a
  set f := fun x: ℝ => k * x + c
  let f_k := fun x: ℝ => k * x
  have hf_k: ContinuousAt (f_k) a := by
    apply ContinuousPractice.continuous_mul_const
  apply ContinuousAt.add_const hf_k c

-- 2. Произведение двух непрерывных функций

-- Пусть `f g : ℝ → ℝ` непрерывны в `a`.

-- Сформулируй и докажи, что

-- ```lean
-- x ↦ f x * g x
-- ```

-- тоже непрерывна в `a`.

-- Здесь цель — не ε–δ, а именно работа с `ContinuousAt` как с готовым свойством.

theorem continuous_fun_mul
  (a : ℝ)
  (f g : ℝ -> ℝ)
  (hf : ContinuousAt f a)
  (hg : ContinuousAt g a):
  ContinuousAt (fun x: ℝ => f x * g x) a := by
  apply ContinuousAt.mul
  exact hf
  exact hg

-- 3. Собрать более сложную функцию

-- Используя предыдущие результаты, докажи непрерывность в произвольной точке `a` функции

-- x ↦ (p * x + q) * (r * x + s)

-- для любых `p q r s : ℝ`.

-- Здесь уже хочется, чтобы ты использовал свои именованные теоремы как маленькую библиотеку, а не снова доказывал всё снизу.

theorem continuous_affine_fun_mul
  (p q r s a: ℝ)
  : ContinuousAt (fun x: ℝ => (p * x + q) * (r * x + s)) a := by
  set fpq := fun x:ℝ => (p * x + q)
  set frs := fun x:ℝ => (r * x + s)
  set fpqrs := fun x:ℝ => fpq x * frs x
  apply continuous_fun_mul
  apply continuous_affine_fun
  apply continuous_affine_fun


end ContinuousAlgebraPractice
