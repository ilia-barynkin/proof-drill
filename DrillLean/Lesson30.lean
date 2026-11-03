import Mathlib

open Filter
open scoped Topology

set_option autoImplicit false

namespace SubsequencePractice

/-!
  Lesson30 — Подпоследовательности и критерий расходимости.

  Подпоследовательность u — это u (φ n), где φ : ℕ → ℕ
  выбирает индексы в строго возрастающем порядке.
  В Lean пишем StrictMono φ.

  Смысл: если u n → L, то любая подпоследовательность
  тоже стремится к L. Обратное неверно: одна подпоследовательность
  может сходиться, хотя исходная последовательность расходится.

  Инструменты:

    (hφ : StrictMono φ).tendsto_atTop

  доказывает Tendsto φ atTop atTop. Так мы получаем
  возможность использовать композицию:

    hu.comp hφ.tendsto_atTop

  для последовательности u ∘ φ.

  Ещё один известный результат:

    tendsto_nhds_unique

  утверждает, что у одной сходящейся последовательности
  не может быть двух различных пределов.

  Нужные леммы проверены в документации mathlib.
  Сигнатуры и доказательства в упражнениях пишешь самостоятельно.
-/

#check StrictMono.tendsto_atTop
#check Filter.Tendsto.comp
#check tendsto_nhds_unique

-- Пример: составление двух пределов через фильтры.
example (u : ℕ → ℝ) (φ : ℕ → ℕ) (L : ℝ)
    (hu : Tendsto u atTop (𝓝 L))
    (hφ : Tendsto φ atTop atTop) :
    Tendsto (u ∘ φ) atTop (𝓝 L) := by
  exact hu.comp hφ

/- 1. subsequence_preserves_limit

   Пусть u : ℕ → ℝ, φ : ℕ → ℕ, L : ℝ.
   Известно:
     Tendsto u atTop (𝓝 L);
     StrictMono φ.

   Докажи:
     Tendsto (fun n => u (φ n)) atTop (𝓝 L).

   Используй проверенную связь StrictMono с Tendsto atTop.
   Не нужно вручную искать номер N для подпоследовательности.
-/

/- 2. continuous_image_of_subsequence

   Пусть u : ℕ → ℝ, φ : ℕ → ℕ, f : ℝ → ℝ, a : ℝ.
   Известно:
     Tendsto u atTop (𝓝 a);
     StrictMono φ;
     ContinuousAt f a.

   Докажи:
     Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f a)).

   Переиспользуй №1 и знакомую композицию через
   ContinuousAt.tendsto. Других понятий непрерывности нет.
-/

/- 3. subsequence_limit_is_unique

   Пусть u : ℕ → ℝ, φ : ℕ → ℕ, A B : ℝ.
   Известно:
     Tendsto u atTop (𝓝 A);
     StrictMono φ;
     Tendsto (fun n => u (φ n)) atTop (𝓝 B).

   Докажи:
     A = B.

   Используй №1 и единственность предела.
   Не нужно сравнивать A и B через неравенства.
-/

/- 4. distinct_subsequence_limits_imply_divergence

   Пусть u : ℕ → ℝ, φ ψ : ℕ → ℕ, A B : ℝ.
   Известно:
     StrictMono φ;
     StrictMono ψ;
     Tendsto (fun n => u (φ n)) atTop (𝓝 A);
     Tendsto (fun n => u (ψ n)) atTop (𝓝 B);
     A ≠ B.

   Докажи:
     ¬ ∃ L : ℝ, Tendsto u atTop (𝓝 L).

   Идея: если бы существовал общий предел L, обе
   подпоследовательности должны были бы сходиться к L.
   Тогда №3 приведёт к противоречию.
-/

end SubsequencePractice
