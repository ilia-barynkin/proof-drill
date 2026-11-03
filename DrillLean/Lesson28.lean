import Mathlib

open Filter
open scoped Topology

set_option autoImplicit false

namespace LocalOrderPractice

/-!
  Lesson28 — Локальная устойчивость строгого порядка.

  В Lesson20 строгий порядок пределов давал неравенство
  на хвосте последовательностей. Здесь похожий принцип
  для НЕПРЕРЫВНЫХ функций около заданной точки.

  Важное различие:

    ∀ᶠ x in 𝓝 a, P x      — P верно около точки a;
    ∀ᶠ n in atTop, P n   — P верно на хвосте по n.

  Из ContinuousAt f a можно получить Tendsto f (𝓝 a) (𝓝 (f a)).
  Если f a < g a, то рядом с a по-прежнему f x < g x.
  Проверенная лемма mathlib:

    (hf : ContinuousAt f a).eventually_lt hg hfg

  где hg : ContinuousAt g a, hfg : f a < g a.
  Она даёт ∀ᶠ x in 𝓝 a, f x < g x.

  Аналогично:

    (hg : ContinuousAt g a).eventually_ne hne

  где hne : g a ≠ 0, даёт ∀ᶠ x in 𝓝 a, g x ≠ 0.

  Чтобы перенести условие из окрестности точки на хвост
  последовательности u, сходящейся к a, используй:

    hu.eventually hlocal

  где hu : Tendsto u atTop (𝓝 a),
      hlocal : ∀ᶠ x in 𝓝 a, P x.

  Для объединения двух Eventually известен filter_upwards.
  Задачи НЕ требуют раскрытия определения предела через ε–N.
  Сигнатуры и доказательства всех упражнений пишешь сам.
-/

#check ContinuousAt.eventually_lt
#check ContinuousAt.eventually_ne
#check Filter.Tendsto.eventually

-- Пример: положительность непрерывной функции сохраняется локально.
example (f : ℝ → ℝ) (a : ℝ)
    (hf : ContinuousAt f a) (hpos : 0 < f a) :
    ∀ᶠ x in 𝓝 a, 0 < f x := by
  have hzero : ContinuousAt (fun _ : ℝ => (0 : ℝ)) a :=
    continuousAt_const
  exact hzero.eventually_lt hf hpos

/- 1. strict_order_has_middle_value

   Пусть f g : ℝ → ℝ, a : ℝ и f a < g a.

   Докажи: существует число c : ℝ, для которого

     f a < c ∧ c < g a.

   Это подготовка к локальному сравнению: между двумя
   различными значениями можно расположить фиксированную границу.
   Число c можно выбрать самому; для арифметики подходит linarith.
-/

/- 2. local_strict_separation

   Пусть f g : ℝ → ℝ непрерывны в точке a,
   причём f a < g a.

   Докажи: существует c : ℝ, такое что

     (∀ᶠ x in 𝓝 a, f x < c) ∧
     (∀ᶠ x in 𝓝 a, c < g x).

   Используй №1 и eventually_lt с постоянной функцией.
   Если нужна непрерывность постоянной функции:

     continuousAt_const

   Обе границы должны действовать возле ОДНОЙ точки a.
-/

/- 3. locally_nonzero_denominator

   Пусть g : ℝ → ℝ непрерывна в a и g a ≠ 0.

   Докажи:

     ∀ᶠ x in 𝓝 a, g x ≠ 0.

   Прямое применение проверенной леммы eventually_ne;
   никакой дополнительной оценки модуля не требуется.
-/

/- 4. order_and_nonzero_along_sequence

   Пусть f g : ℝ → ℝ непрерывны в a,
   f a < g a и g a ≠ 0.
   Пусть u : ℕ → ℝ и Tendsto u atTop (𝓝 a).

   Докажи:

     ∀ᶠ n in atTop,
       f (u n) < g (u n) ∧ g (u n) ≠ 0.

   Собери два локальных свойства через filter_upwards,
   затем перенеси их вдоль u с помощью hu.eventually.
   Здесь нет нового определения сходимости.
-/

end LocalOrderPractice
