import Mathlib
import LeanTeX

open Filter
open scoped Topology

set_option autoImplicit false
set_option pp.showLetValues true

namespace ContinuousExtensionPractice

/-!
  Lesson27 — Единственность непрерывного продолжения.

  Если две функции непрерывны в точке a и совпадают
  во всех остальных точках, то они обязаны совпадать
  и в a. Для доказательства используем конкретную
  последовательность u n ≠ a, которая стремится к a.

  Здесь важно различать два направления:

    hf.tendsto.comp hu

  из ContinuousAt f a и Tendsto u atTop (𝓝 a)
  даёт Tendsto (f ∘ u) atTop (𝓝 (f a)).

  В этом уроке НЕ требуется доказывать ContinuousAt
  по утверждению обо всех последовательностях.
  Направление используется только от непрерывности
  к пределу вдоль уже построенной последовательности.

  Для задания №1 разрешается готовый предел mathlib:

    tendsto_one_div_add_atTop_nhds_zero_nat

  Его тип можно увидеть через #check ниже. Это
  именно предел 1 / ((n : ℝ) + 1), а не предположение,
  что он уже был доказан в Lesson25.

  Для единственности предела используй:

    tendsto_nhds_unique

  Для равенства функций, заданного по каждому x,
  знакомая тактика funext x; для if — by_cases.
  Сигнатуры и доказательства составляй самостоятельно.
-/

#check tendsto_one_div_add_atTop_nhds_zero_nat
#check tendsto_nhds_unique

-- Пример: именно так переходят от непрерывности
-- к пределу вдоль ДАННОЙ последовательности.
example (f : ℝ → ℝ) (a : ℝ) (u : ℕ → ℝ)
    (hf : ContinuousAt f a)
    (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun n => f (u n)) atTop (𝓝 (f a)) := by
  exact hf.tendsto.comp hu

/- 1a. approach_off_point_limit

   Пусть a : ℝ и
     u n = a + 1 / ((n : ℝ) + 1).

   Докажи:
     Tendsto u atTop (𝓝 a).

   Назови теорему approach_off_point_limit.
   Разрешается использовать готовый предел указанной
   выше последовательности 1 / (n + 1).
-/


theorem approach_off_point_limit
  (a : ℝ) :
  Tendsto (fun n: ℕ => a + 1 / (↑n + 1)) atTop (𝓝 a) := by
    have h:= (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const a
    simp_all only [zero_add]
    simp only [add_comm] at h
    exact h



/- 1b. approach_off_point_ne

   Для того же u докажи:
     ∀ n : ℕ, u n ≠ a.

   Назови теорему approach_off_point_ne.
   Это алгебра и положительность n + 1, не анализ.
-/
  theorem approach_off_point_ne
    (a : ℝ):
    let u : ℕ -> ℝ := fun (n :ℕ) => a + 1 / (↑n + 1)
    ∀ n : ℕ, u n ≠ a := by
      intro u n
      simp_all only [u]
      by_contra! h
      simp_all
      linarith

/- 2. continuous_extension_unique

   Пусть f g : ℝ → ℝ и a : ℝ.
   Известно:
     ContinuousAt f a
     ContinuousAt g a
     ∀ x : ℝ, x ≠ a → f x = g x

   Докажи:
     f a = g a.

   Используй последовательность из №1, композицию
   с ContinuousAt (см. пример) и единственность предела.
   В частности, НИКАКОЙ новой последовательности
   извлекать из гипотез ContinuousAt не нужно.
-/

-- Меняем значение функции f в одной точке a.
noncomputable def pointOverride (f : ℝ → ℝ) (a c x : ℝ) : ℝ :=
  if x = a then c else f x

/- 3. point_override_continuous_iff

   Пусть f : ℝ → ℝ, a c : ℝ и
     ContinuousAt f a.

   Докажи:
     ContinuousAt (pointOverride f a c) a ↔ c = f a.

   Одно направление использует №2.
   Для другого достаточно доказать равенство функций
   при c = f a (через funext и разбор x = a).
   Применять последовательный критерий непрерывности
   в обратную сторону не требуется.
-/

end ContinuousExtensionPractice
