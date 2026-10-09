import Mathlib
import DrillLean.Lesson16

open Filter
open scoped Topology Real Metric

open ContinuousPractice
open ContinuousAlgebraPractice

set_option autoImplicit false

namespace ContinuousCompositionPractice

set_option maxHeartbeats 2000000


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
  exact hg.comp hf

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
  exact (hf.const_mul k).add_const c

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

theorem affine_image_seq_limit
  (u: ℕ → ℝ)
  (L: ℝ)
  (hu: Tendsto u atTop (𝓝 L)):
  ∀ k c : ℝ, Tendsto (fun n: ℕ => k * u n + c) atTop (𝓝 (k * L + c)) := by
  intro k c
  exact (continuous_affine_fun k c L).tendsto.comp hu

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

theorem continuous_double_image_limit
  (u : ℕ → ℝ)
  (a: ℝ)
  (hu: Tendsto u atTop (𝓝 a))
  (f: ℝ → ℝ)
  (hf: ContinuousAt f a)
  (g: ℝ → ℝ)
  (gf: ContinuousAt g (f a)):
  Tendsto (fun n => g (f (u n))) atTop (𝓝 (g (f a))) := by
  exact gf.tendsto.comp (hf.tendsto.comp hu)

end ContinuousCompositionPractice
