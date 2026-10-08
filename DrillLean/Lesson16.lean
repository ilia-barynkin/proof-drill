import Mathlib
import Lesson15
open Filter
open scoped Topology Real Metric
set_option autoImplicit false

namespace ContinuousAlgebraPractice

-- Главный смысл `Lesson16`: перестать воспринимать `ContinuousAt` только как штуку, которую надо немедленно раскрыть. Теперь это свойство, из которого можно строить другие свойства. Mathlib как раз специально даёт для этого удобные леммы в projection-стиле. [Lean Community](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Continuous.html)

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

theorem affine_fun_cont:
  ∀ k c a : ℝ, ContinuousAt (fun x: ℝ => k * x + c) a := by
  intro k c a
  set f := fun x: ℝ => k * x + c
  let f_k := fun x: ℝ => k * x
  have f_k: ContinuousAt (f_k) a := by
    continuous
  let f_c := fun x: ℝ => c

  have hf: f = f_k + f_c := by
    funext x
    rfl
  sorry




-- 2. Произведение двух непрерывных функций

-- Пусть `f g : ℝ → ℝ` непрерывны в `a`.

-- Сформулируй и докажи, что

-- ```lean
-- x ↦ f x * g x
-- ```

-- тоже непрерывна в `a`.

-- Здесь цель — не ε–δ, а именно работа с `ContinuousAt` как с готовым свойством.

-- 3. Собрать более сложную функцию

-- Используя предыдущие результаты, докажи непрерывность в произвольной точке `a` функции

-- ```lean
-- x ↦ (p * x + q) * (r * x + s)
-- ```

-- для любых `p q r s : ℝ`.

-- Здесь уже хочется, чтобы ты использовал свои именованные теоремы как маленькую библиотеку, а не снова доказывал всё снизу.

end ContinuousAlgebraPractice
