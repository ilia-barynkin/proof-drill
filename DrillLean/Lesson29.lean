import Mathlib

open Filter
open scoped Topology

set_option autoImplicit false

namespace RecurrenceLimitPractice

/-!
  Lesson29 — Предел рекуррентной последовательности и неподвижная точка.

  Рассмотрим рекурсию u (n + 1) = f (u n).
  Если u n → L и f непрерывна в L, то обязательно f L = L.
  Равенство f L = L называется условием неподвижной точки.

  Не путай два направления:

  * Из известной сходимости рекурсии можно найти возможный предел.
  * Из равенства f L = L сходимость рекурсии ещё НЕ следует.

  Нужен один уже знакомый факт: сдвиг по индексу не меняет
  предел последовательности. Проверенная лемма:

      tendsto_add_atTop_iff_nat k

  Она связывает сходимость u и (fun n => u (n + k)).
  Проверить её точный тип можно командой #check ниже.

  Другие инструменты, уже введённые раньше:
    hf.tendsto.comp hu       — предел f (u n) из непрерывности;
    tendsto_nhds_unique     — единственность предела;
    congr'                  — перенос по равенству на хвосте.

  Чтобы не строить непрерывность аффинной функции вручную,
  можно применить тактику fun_prop (пример ниже).

  Сигнатуры и доказательства всех четырёх упражнений
  составляешь сам. Не нужно раскрывать ε–N.
-/

#check tendsto_add_atTop_iff_nat
#check tendsto_nhds_unique

-- Пример 1. Предел сохраняется при сдвиге индекса на единицу.
example (u : ℕ → ℝ) (L : ℝ)
    (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n => u (n + 1)) atTop (𝓝 L) := by
  exact (tendsto_add_atTop_iff_nat 1).mpr hu

-- Пример 2. Линейная функция непрерывна.
example (a b : ℝ) :
    Continuous (fun x : ℝ => a * x + b) := by
  fun_prop

/- 1. shifted_sequence_limit_iff

   Пусть u : ℕ → ℝ, L : ℝ, k : ℕ.

   Докажи эквивалентность:

     Tendsto (fun n => u (n + k)) atTop (𝓝 L)
       ↔ Tendsto u atTop (𝓝 L).

   В примере показано одно направление для k = 1.
   Здесь формализуй оба направления для произвольного k.
-/

/- 2. convergent_recursion_has_fixed_point

   Пусть u : ℕ → ℝ, f : ℝ → ℝ и L : ℝ.
   Известно:
     Tendsto u atTop (𝓝 L);
     ContinuousAt f L;
     ∀ n : ℕ, u (n + 1) = f (u n).

   Докажи:
     f L = L.

   Сравни пределы последовательностей u (n + 1)
   и f (u n). Для их равенства используй условие рекурсии.
   Единственность предела — уже известный инструмент.
-/

/- 3. affine_recursion_possible_limit

   Пусть u : ℕ → ℝ и a b L : ℝ.
   Известно:
     Tendsto u atTop (𝓝 L);
     a ≠ 1;
     ∀ n : ℕ, u (n + 1) = a * u n + b.

   Докажи:
     L = b / (1 - a).

   Используй №2 с f(x) = a*x + b.
   Непрерывность f показана во втором примере.
   После нахождения уравнения для L останется алгебра.
-/

/- 4. nonzero_constant_step_cannot_converge

   Пусть u : ℕ → ℝ и c : ℝ, c ≠ 0.
   Известно:
     ∀ n : ℕ, u (n + 1) = u n + c.

   Докажи:
     ¬ ∃ L : ℝ, Tendsto u atTop (𝓝 L).

   Наличие предела противоречило бы условию неподвижной точки
   для f(x) = x + c. Используй №2, а не ε–N.
-/

end RecurrenceLimitPractice
