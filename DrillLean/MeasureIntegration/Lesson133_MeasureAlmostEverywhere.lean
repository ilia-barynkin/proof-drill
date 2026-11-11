import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.MeasureIntegration.Lesson133

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-!
Урок 133. Мера и почти всюду

Цель: совмещать счётную аддитивность с рассуждениями вне множества меры ноль.
Перед началом: №132; расширенные неотрицательные числа ℝ≥0∞; фильтры.

μ : Measure α принимает произвольное s : Set α, результат μ s : ℝ≥0∞.
Мера продолжена на неизмеримые множества через инфимум измеримых
надмножеств. Субаддитивность не требует измеримости, равенство для
счётного объединения использует измеримость и попарную непересекаемость.
∀ᵐ x ∂μ, P x означает ∀ᶠ x in ae μ, P x. Это не ∀ x.
f =ᵐ[μ] g — почти всюду равенство; filter_upwards совмещает ae-условия.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check measure_eq_iInf
#check measure_iUnion_le
#check MeasureTheory.Measure.m_iUnion
#check Filter.Eventually.and

example (s : Set α) : μ s = ⨅ (t : Set α) (_ : s ⊆ t) (_ : MeasurableSet t), μ t :=
  measure_eq_iInf s

example {P : α → Prop} : (∀ᵐ x ∂μ, P x) ↔ ∀ᶠ x in ae μ, P x := Iff.rfl

/- 1. union_subadditive

Параметры и условия:
  (s : ℕ → Set α)
Цель:
  μ (⋃ n, s n) ≤ ∑' n, μ (s n)

-/
-- Моё прочтение:
-- Здесь напиши theorem union_subadditive и доказательство.

/- 2. disjoint_countable_additivity

Параметры и условия:
  (s : ℕ → Set α) (hs : ∀ n, MeasurableSet (s n)) (hd : Pairwise (Disjoint on s))
Цель:
  μ (⋃ n, s n) = ∑' n, μ (s n)

-/
-- Моё прочтение:
-- Здесь напиши theorem disjoint_countable_additivity и доказательство.

/- 3. ae_conjunction

Параметры и условия:
  {P Q : α → Prop} (hP : ∀ᵐ x ∂μ, P x) (hQ : ∀ᵐ x ∂μ, Q x)
Цель:
  ∀ᵐ x ∂μ, P x ∧ Q x

-/
-- Моё прочтение:
-- Здесь напиши theorem ae_conjunction и доказательство.

/- 4. ae_transitive_equality

Параметры и условия:
  {f g h : α → ℝ} (hfg : f =ᵐ[μ] g) (hgh : g =ᵐ[μ] h)
Цель:
  f =ᵐ[μ] h

-/
-- Моё прочтение:
-- Здесь напиши theorem ae_transitive_equality и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Назови условия аддитивности и сравни с субаддитивностью.
Почему из ae_conjunction нельзя извлечь свидетеля безусловно (например, при μ=0)?
-/

end DrillLean.MeasureIntegration.Lesson133
