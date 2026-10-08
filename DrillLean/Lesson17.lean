import Mathlib
import DrillLean.Lesson16

open Filter
open scoped Topology Real Metric

open ContinuousAlgebraPractice

set_option autoImplicit false

namespace ContinuousCompositionPractice


/- ============================================================
   1. continuous_comp_at

Пусть

    f : ℝ → ℝ
    g : ℝ → ℝ

f непрерывна в a,
g непрерывна в f a.

Сформулируй и докажи:

    g ∘ f

непрерывна в a.

Здесь специально используй ContinuousAt.comp.
ε–δ не раскрывай.
-/

theorem continuous_comp_at
  (f : ℝ → ℝ)
  (g : ℝ → ℝ)
  (a : ℝ)
  (hf : ContinuousAt f a)
  (hg : ContinuousAt g (f a)):
  ContinuousAt (g ∘ f) a := by
  apply ContinuousAt.comp
  exact hg
  exact hf

/- ============================================================
   2. continuous_affine_after_fun

Пусть f непрерывна в a.

Для любых k c : ℝ докажи непрерывность

    x ↦ k * f x + c

в точке a.

Используй:
  - continuous_affine_fun из Lesson16;
  - результат №1.

Идея: сначала рассмотри функцию

    y ↦ k * y + c

а потом композицию с f.
-/

theorem continuous_affine_after_fun
  (f : ℝ -> ℝ)
  (a : ℝ)
  (hf: ContinuousAt f a):
  ∀ k c: ℝ, ContinuousAt (fun x: ℝ => k * f x + c) a := by
  intro k c
  set g: ℝ → ℝ := (fun y: ℝ => k * y + c)
  have hg : ContinuousAt g a := by
    apply ContinuousAlgebraPractice.continuous_affine_fun
  set fg := fun x : ℝ => g (f x)
  have hgf : (fun x: ℝ => (g ∘ f) x) = (fun x: ℝ => g (f x)) := by
    funext x
    --aesop?
    simp_all only [Function.comp_apply, g]
  apply?




/- ============================================================
   3. affine_image_seq_limit

Пусть

    u n → L.

Для любых k c : ℝ докажи:

    k * u n + c → k * L + c.

Не раскрывай ни Tendsto, ни ε–N.

Здесь впервые специально собери цепочку:

    atTop
      --u--> 𝓝 L
      --affine--> 𝓝 (k * L + c)

Нужны continuous_affine_fun, .tendsto и Tendsto.comp.
-/

-- theorem affine_image_seq_limit ...


/- ============================================================
   4. continuous_double_image_limit

Пусть

    u n → a,
    f непрерывна в a,
    g непрерывна в f a.

Докажи:

    g (f (u n)) → g (f a).

То есть сформулируй предел последовательности

    n ↦ g (f (u n)).

Можно идти двумя путями:

  1) сначала собрать непрерывность g ∘ f;
  2) сразу соединить три Tendsto.

Выбирай сам.
-/

-- theorem continuous_double_image_limit ...


end ContinuousCompositionPractice
