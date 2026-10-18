import Mathlib
import DrillLean.Lesson24

open Algebra
open Filter
open Topology Field

set_option autoImplicit false

namespace QuotientLimitPractice

/- ============================================================
   1. inverse_limit

   Дана последовательность u : ℕ → ℝ и число L : ℝ.

   Известно:
     Tendsto u atTop (𝓝 L)
     L ≠ 0

   Доказать:
     Tendsto (fun n => 1 / u n) atTop (𝓝 (1 / L))

   Используй результаты Lesson24 об отделённости
   знаменателя от нуля и оценке обратной величины.

   Не требуется предполагать, что все u n ≠ 0.
-/

theorem inverse_limit
  (u: ℕ -> ℝ)
  (L: ℝ)
  (hL: L ≠ 0)
  (hu: Tendsto u atTop (𝓝 L)):
  (Tendsto (1/u) atTop (𝓝 (1/L))) := by
  have hu_0:= hu.sub_const L
  simp_all only [sub_self, one_div]
  have h := vanishing_quotient (fun x => u x - L) (fun x => u x) L hL hu_0 hu
  --clear hu_0
  -- clear hu
  simp_all only [Metric.tendsto_atTop, dist, sub_zero]
  intro ε a
  simp_all only [gt_iff_lt, ge_iff_le, Pi.div_apply, Pi.inv_apply]
  have _0 : ε * |L| > 0 := by
    positivity
  have _1 : |L| > 0 := by
    positivity
  specialize h (ε * |L|) _0
  specialize hu |L| _1
  rcases hu with ⟨N, hu⟩
  rcases h with ⟨N', h⟩
  let Nm := max N N'
  apply Exists.intro (N + N')
  intro n hn
  have _2 : n ≥ N := by
    linarith
  have _3 : n ≥ N' := by
    linarith
  specialize h n _3
  specialize hu n _2
  rw [sub_div, div_self] at h
  rw [abs_sub_comm]
  replace h : (|1 - L / u n|) / |L| < ε := by
    exact (div_lt_iff₀ _1).mpr h

  conv at h =>
    pattern |1 - L / u _| / |L|
    rw [←abs_div]

  simp_all only [abs_lt]
  obtain ⟨left, right⟩ := h
  constructor
  field_simp at *
  linarith
  field_simp at *
  exact right

  have _4 : |u n| - |L| ≤ |u n - L| := by
    exact abs_sub_abs_le_abs_sub (u n) L
  --have _5 :
  have _5 : |u n| - |L| < |L| := by
    linarith
  have _6 : |u n| < 2 * |L| := by linarith
  simp only [abs_lt] at _6
  obtain ⟨l, r⟩ := _6












/- ============================================================
   2. quotient_limit

   Даны последовательности u v : ℕ → ℝ
   и числа A B : ℝ.

   Известно:
     Tendsto u atTop (𝓝 A)
     Tendsto v atTop (𝓝 B)
     B ≠ 0

   Доказать:
     Tendsto
       (fun n => u n / v n)
       atTop
       (𝓝 (A / B))

   Используй inverse_limit и ранее доказанное
   правило предела произведения.
-/

/- ============================================================
   3. quotient_continuous_at

   Даны функции f g : ℝ → ℝ и точка a : ℝ.

   Известно:
     ContinuousAt f a
     ContinuousAt g a
     g a ≠ 0

   Доказать:
     ContinuousAt (fun x => f x / g x) a

   Используй quotient_limit и последовательностное
   определение непрерывности.

   Не используй готовую теорему mathlib
   о непрерывности частного.
-/

/- ============================================================
   4. rational_sequence_limit

   Рассмотрим последовательность:

     r n = (3 + 1 / ((n : ℝ) + 1)) /
           (2 + 1 / ((n : ℝ) + 1))

   Доказать:
     Tendsto r atTop (𝓝 (3 / 2 : ℝ))

   Определи r самостоятельно или запиши
   последовательность непосредственно в Tendsto.

   Используй quotient_limit и известный предел:

     Tendsto
       (fun n : ℕ => 1 / ((n : ℝ) + 1))
       atTop
       (𝓝 0)

   Не раскрывай ε-N определение предела.
-/

end QuotientLimitPractice
