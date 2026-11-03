import Mathlib

open Filter
open scoped Topology

set_option autoImplicit false

namespace CauchySequencesPractice

/-!
  Lesson31 — Критерий Коши и полнота ℝ.

  Раньше мы доказывали, что u n → L, то есть предел L
  был уже известен. Теперь учимся доказывать существование
  предела без предварительного знания его значения.

  Последовательность называется фундаментальной (Коши), если
  её члены с достаточно большими индексами сколь угодно
  близки друг к другу. В Lean это CauchySeq u.

  Для ℝ верна эквивалентность:

    CauchySeq u
      ↔ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
          dist (u m) (u n) < ε.

  Она называется Metric.cauchySeq_iff.
  Вещественные числа полны: всякая фундаментальная
  последовательность действительных чисел имеет предел.

  Проверенные инструменты:

    (hu : Tendsto u atTop (𝓝 L)).cauchySeq
      — сходящаяся последовательность фундаментальна;

    cauchySeq_tendsto_of_complete hu
      — фундаментальная последовательность в ℝ сходится;

    (hu : CauchySeq u).comp_tendsto hφ
      — при hφ : Tendsto φ atTop atTop подпоследовательность
        фундаментальной последовательности фундаментальна;

    tendsto_nhds_of_cauchySeq_of_subseq hu hφ hlim
      — если фундаментальная последовательность имеет сходящуюся
        подпоследовательность, сходится и вся последовательность.

  В последнем результате hφ : Tendsto φ atTop atTop.
  Для StrictMono φ он получается через hφ.tendsto_atTop.

  Это урок про смысл фундаментальности, а не про ручные
  треугольные оценки. Новых ε–N доказательств не требуется.
  Сигнатуры и доказательства всех упражнений — самостоятельно.
-/

#check Metric.cauchySeq_iff
#check Filter.Tendsto.cauchySeq
#check cauchySeq_tendsto_of_complete
#check CauchySeq.comp_tendsto
#check tendsto_nhds_of_cauchySeq_of_subseq

-- Пример 1. Читаем математическое определение фундаментальности.
example (u : ℕ → ℝ) :
    CauchySeq u ↔
      ∀ ε > 0, ∃ N : ℕ,
        ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε :=
  Metric.cauchySeq_iff

-- Пример 2. Полнота ℝ гарантирует существование предела.
example (u : ℕ → ℝ) (hu : CauchySeq u) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) := by
  exact cauchySeq_tendsto_of_complete hu

/- 1. convergent_sequence_is_cauchy

   Пусть u : ℕ → ℝ и L : ℝ.
   Известно: Tendsto u atTop (𝓝 L).

   Докажи: CauchySeq u.

   Это направление критерия Коши не нуждается в полноте ℝ.
   Можно использовать hu.cauchySeq.
-/

/- 2. cauchy_subsequence

   Пусть u : ℕ → ℝ, φ : ℕ → ℕ.
   Известно:
     CauchySeq u;
     StrictMono φ.

   Докажи: CauchySeq (fun n => u (φ n)).

   Используй сохранение фундаментальности при композиции
   с φ, уходящей в бесконечность.
-/

/- 3. cauchy_with_convergent_subsequence

   Пусть u : ℕ → ℝ, φ : ℕ → ℕ, L : ℝ.
   Известно:
     CauchySeq u;
     StrictMono φ;
     Tendsto (fun n => u (φ n)) atTop (𝓝 L).

   Докажи: Tendsto u atTop (𝓝 L).

   Это ОБРАТНОЕ направление, которого не было в Lesson30:
   здесь существенно нужна фундаментальность u.
   Используй указанную выше теорему о сходящейся подпоследовательности.
-/

/- 4. continuous_image_of_real_cauchy_sequence

   Пусть u : ℕ → ℝ и f : ℝ → ℝ.
   Известно:
     CauchySeq u;
     Continuous f.

   Докажи:
     CauchySeq (fun n => f (u n)).

   Почему это верно: в ℝ последовательность u сходится
   по полноте, непрерывность сохраняет её предел, а значит
   последовательность f (u n) тоже фундаментальна.

   ВАЖНО: в произвольном НЕполном метрическом пространстве
   одной лишь непрерывности f было бы недостаточно.
   Здесь мы используем полноту именно ℝ.
-/

end CauchySequencesPractice
