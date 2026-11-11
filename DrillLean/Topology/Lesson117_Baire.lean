import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.Topology.Lesson117

/-!
Урок 117. Полнота и вложенные шары: доказательство Бэра
Источник: Mathematics in Lean, 11.2 Metric spaces.

Предпосылки: №115–116; индукция по ℕ, конечные суммы, геометрическая
прогрессия, выбор свидетелей choose. choose! извлекает функции-свидетели
из семейства существований, сохраняя зависимость от исходных аргументов. Это длинный урок: раздели на четыре занятия.
CauchySeq u означает близость всех достаточно поздних пар u m, u n.
CompleteSpace X превращает фундаментальность в существование предела.
Dense s означает closure s = univ (эквивалентно ∀ x, x ∈ closure s).
Готовый локальный шаг ниже выбирает маленький замкнутый шар внутри
плотного открытого множества. Это подготовка, а не доказательство теоремы Бэра.
Четыре задания реконструируют: геометрическую оценку, вложенность, предел
в замкнутых множествах, затем плотность счётного пересечения.
Внутри урока можно использовать свои ранее доказанные задания.
В финальном задании не используй готовую теорему Бэра: цель — собрать доказательство.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

#check Metric.cauchySeq_iff
#check Metric.cauchySeq_iff'
#check dist_le_range_sum_dist
#check sum_geometric_two_le
#check tendsto_pow_atTop_nhds_zero_of_lt_one
#check mem_closure_iff_nhds_basis
#check Filter.eventually_ge_atTop

open Metric Finset
open scoped BigOperators

example {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℕ → X)
    (hu : CauchySeq u) : ∃ x, Tendsto u atTop (𝓝 x) :=
  cauchySeq_tendsto_of_complete hu

theorem local_closed_ball {X : Type*} [MetricSpace X]
    (f : ℕ → Set X) (ho : ∀ n, IsOpen (f n)) (hd : ∀ n, Dense (f n)) :
    ∀ (n : ℕ) (x : X), ∀ δ > 0, ∃ y : X, ∃ r > 0,
      r ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
      closedBall y r ⊆ closedBall x δ ∩ f n := by
  intro n x δ δpos
  have : x ∈ closure (f n) := hd n x
  rcases Metric.mem_closure_iff.1 this (δ / 2) (half_pos δpos) with ⟨y, ys, xy⟩
  rw [dist_comm] at xy
  obtain ⟨r, rpos, hr⟩ : ∃ r > 0, closedBall y r ⊆ f n :=
    nhds_basis_closedBall.mem_iff.1 (isOpen_iff_mem_nhds.1 (ho n) y ys)
  refine ⟨y, min (min (δ / 2) r) (((1 / 2 : ℝ) ^ (n + 1))), ?_, ?_, fun z hz ↦ ⟨?_, ?_⟩⟩
  show 0 < min (min (δ / 2) r) (((1 / 2 : ℝ) ^ (n + 1)))
  exact lt_min (lt_min (half_pos δpos) rpos) (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1))
  show min (min (δ / 2) r) (((1 / 2 : ℝ) ^ (n + 1))) ≤ ((1 / 2 : ℝ) ^ (n + 1))
  exact min_le_right _ _
  show z ∈ closedBall x δ
  exact
    calc
      dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
      _ ≤ min (min (δ / 2) r) (((1 / 2 : ℝ) ^ (n + 1))) + δ / 2 := (add_le_add hz xy.le)
      _ ≤ δ / 2 + δ / 2 := (add_le_add_left ((min_le_left _ _).trans (min_le_left _ _)) _)
      _ = δ := add_halves δ

  show z ∈ f n
  exact
    hr
      (calc
        dist z y ≤ min (min (δ / 2) r) (((1 / 2 : ℝ) ^ (n + 1))) := hz
        _ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
        )

/- 1. geometric_cauchy
Дано:
  {X : Type*} [MetricSpace X] {u : ℕ → X} (hu : ∀ n : ℕ, dist (u n) (u (n + 1)) ≤ (1 / 2 : ℝ) ^ n)
Докажи:
  CauchySeq u
Докажи через конечную сумму расстояний и Metric.cauchySeq_iff'.
Здесь изучается доказательство оценки, а не вызов готовой геометрической леммы.
-/
-- Моё прочтение:
-- Здесь напиши theorem geometric_cauchy и доказательство.

/- 2. nested_tail
Дано:
  {X : Type*} (S : ℕ → Set X) (hS : ∀ n, S (n + 1) ⊆ S n)
Докажи:
  ∀ n m : ℕ, n ≤ m → S m ⊆ S n

-/
-- Моё прочтение:
-- Здесь напиши theorem nested_tail и доказательство.

/- 3. limit_in_nested_sets
Дано:
  {X : Type*} [MetricSpace X] (S : ℕ → Set X) (hclosed : ∀ n, IsClosed (S n)) (hnested : ∀ n, S (n + 1) ⊆ S n) (c : ℕ → X) (hc : ∀ n, c n ∈ S n) {y : X} (hy : Tendsto c atTop (𝓝 y))
Докажи:
  ∀ n, y ∈ S n

-/
-- Моё прочтение:
-- Здесь напиши theorem limit_in_nested_sets и доказательство.

/- 4. baire_reconstruction
Дано:
  {X : Type*} [MetricSpace X] [CompleteSpace X] (f : ℕ → Set X) (ho : ∀ n, IsOpen (f n)) (hd : ∀ n, Dense (f n))
Докажи:
  Dense (⋂ n, f n)
Используй подготовленный local_closed_ball; определения c и r и их
инварианты напиши самостоятельно. Подробные математические инварианты — в README.
-/
-- Моё прочтение:
-- Здесь напиши theorem baire_reconstruction и доказательство.

/- По памяти: Где нужны открытость, плотность, полнота? Почему замкнутые шары позволяют перейти к пределу? -/

end DrillLean.Topology.Lesson117
