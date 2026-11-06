import Mathlib

open Filter
open scoped Topology

set_option autoImplicit false

namespace RemovableSingularityPractice

/-!
  Lesson26 — Устранимая особенность и непрерывное продолжение.

  Основная ситуация: (x^2 - a^2)/(x - a) совпадает с x + a
  при x ≠ a, но исходная дробь в точке x = a получает
  значение 0 (в Lean деление на ноль определено).

  Наша цель — восстановить непрерывную функцию, правильно
  определив значение в точке a, и доказать предел дроби
  вдоль последовательности, не попадающей в a на хвосте.

  Важно: никаких неизвестных теорем здесь искать не нужно.
  Инструменты для заданий №3 и №4:

  continuous_iff_continuousAt:
    Continuous f ↔ ∀ x, ContinuousAt f x

  hf.congr' hfg:
    перенос Tendsto с одной функции на другую, если
    hfg : ∀ᶠ n in atTop, f n = g n.

  Поскольку в №4 известно, что u n ≠ a на хвосте,
  по №1 две последовательности совпадут на хвосте.
  Для сборки такого утверждения из условия вида
    ∀ᶠ n in atTop, u n ≠ a
  можно использовать .mono или filter_upwards.

  Никакого последовательного критерия непрерывности в
  обратную сторону здесь не понадобится.
  Сигнатуры и доказательства составляй самостоятельно.
-/

#check continuous_iff_continuousAt
#check Filter.Tendsto.congr'

-- Пример 1: глобальная непрерывность означает
-- непрерывность в каждой конкретной точке.
example (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ) :
    ContinuousAt f a := by
  exact (continuous_iff_continuousAt.mp hf) a

-- Пример 2: перенос предела по равенству на хвосте.
-- Это отдельный маленький пример; он не решает №4.
example (u v : ℕ → ℝ) (L : ℝ)
    (hu : Tendsto u atTop (𝓝 L))
    (h : ∀ᶠ n in atTop, u n = v n) :
    Tendsto v atTop (𝓝 L) := by
  exact hu.congr' h

-- Функция с заполненным значением в точке a.
noncomputable def filledQuotient (a c x : ℝ) : ℝ :=
  if x = a then c
  else (x ^ 2 - a ^ 2) / (x - a)

/- 1. difference_quotient_cancel

   Пусть a x : ℝ, причём x ≠ a.
   Докажи:
     (x ^ 2 - a ^ 2) / (x - a) = x + a.

   Это алгебраическое тождество. Можно использовать
   field_simp и ring; условие x ≠ a действительно нужно.
-/
  theorem difference_quotient_cancel
  (a x : ℝ)
  (hxa: x ≠ a):
  (x^2 - a^2) / (x - a) = x + a := calc
  (x^2 - a^2) / (x - a) = (x - a) * (x + a) / (x - a) := by ring
  _ = (x + a) := by field_simp


/- 2. extension_identity

   Для любого a x : ℝ докажи:
     filledQuotient a (2 * a) x = x + a.

   Разбери случаи x = a и x ≠ a, используй №1.
-/
  theorem extension_identity
  (a x: ℝ):
  filledQuotient a (2 * a) x = x + a := by
   unfold filledQuotient
   split
   rename_i h
   rw [h]
   ring
   rename_i h'
   refine difference_quotient_cancel a x h'


/- 3. extension_continuous

   Для любого a : ℝ докажи:
     Continuous (fun x : ℝ => filledQuotient a (2 * a) x).

   Используй №2 и непрерывность функции x ↦ x + a.
   Continuous здесь означает непрерывность во всех точках.
   Разрешается пользоваться continuous_iff_continuousAt
   либо знакомыми средствами для непрерывных функций.
-/
  theorem extension_continuous
  (a : ℝ):
  Continuous (fun x: ℝ => filledQuotient a (2 * a) x) := by
    have ha : Continuous (fun x => x + a) := by
      exact SeparatelyContinuousAdd.continuous_add_const
    conv =>
      arg 1
      pattern filledQuotient a (2 * a) _
      apply extension_identity a _
    exact ha

/- 4. difference_quotient_limit

   Пусть u : ℕ → ℝ и a : ℝ.
   Известно:
     Tendsto u atTop (𝓝 a)
     ∀ᶠ n in atTop, u n ≠ a

   Докажи:
     Tendsto
       (fun n => (u n ^ 2 - a ^ 2) / (u n - a))
       atTop
       (𝓝 (2 * a)).

   Используй №1, перенос предела по равенству на хвосте
   (Tendsto.congr') и известные свойства пределов суммы.
   Не раскрывай ε–N.
-/

  theorem difference_quotient_limit
  (u : ℕ -> ℝ)
  (a : ℝ)
  (hu: Tendsto u atTop (𝓝 a))
  (hun : ∀ᶠ n in atTop, u n ≠ a):
  Tendsto (fun n => (u n ^ 2 - a ^ 2) / (u n - a)) atTop (𝓝 (2 * a)) := by
    have hu2 := hu.add_const a

    have : a + a = 2 * a := by ring_nf
    conv at hu2 =>
      pattern a + a
      apply this


    apply hu2.congr'
    filter_upwards [hun] with n hn

    conv =>
      arg 2
      apply difference_quotient_cancel
      exact hn



end RemovableSingularityPractice
