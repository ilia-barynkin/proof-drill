import Mathlib

set_option autoImplicit false

namespace DrillLean.Structures.Lesson87

/-!
Урок 87. Ограничения внутри данных: симплексы
Источник: Mathematics in Lean, §7.1.
https://leanprover-community.github.io/mathematics_in_lean/C07_Structures.html

Цель: строить точки симплекса вместе с доказательствами допустимости.
Математика: неотрицательные координаты с суммой 1; выпуклая комбинация
tp + (1−t)q при 0 ≤ t ≤ 1. Fin n — индексы 0,…,n−1; сумма по ним конечна.
Lean: урок 86; constructor, intro, linarith. Новые поля типа Prop хранят доказательства.
В Standard n число n — параметр типа. Поле weight — функция Fin n → ℝ.
noncomputable section разрешает определения с вещественной арифметикой.
Subtype {x : α // P x} хранит значение и доказательство P; .val/.property их извлекают.
Sigma (Σ n, Standard n) хранит n и данные типа Standard n, который зависит от n.
Это отличается от доказательства во втором поле Subtype. Структура LinearEvidence
показывает третий вариант: только свойства заранее заданной функции.

Сначала выполни примеры. Для каждого задания напиши своё прочтение условия,
затем собственную сигнатуру и доказательство/определение. Все условия указаны явно.
Автоматизация разрешена; не подменяй требуемую конструкцию другой с тем же типом.
Файлы независимы: незаконченные задания предыдущего урока не нужны для импорта.
-/

noncomputable section
open scoped BigOperators
structure Standard (n : ℕ) where
  weight : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : (∑ i, weight i) = 1

structure LinearEvidence (f : ℝ → ℝ) : Prop where
  add : ∀ x y, f (x + y) = f x + f y
  scale : ∀ c x, f (c * x) = c * f x

abbrev Positive := {x : ℝ // 0 < x}
abbrev AnySimplex := Σ n : ℕ, Standard n

#check Subtype.ext
#check Finset.sum_add_distrib
#check Finset.mul_sum

def midpoint {n : ℕ} (p q : Standard n) : Standard n where
  weight i := (p.weight i + q.weight i) / 2
  nonneg i := div_nonneg (add_nonneg (p.nonneg i) (q.nonneg i)) (by norm_num)
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, p.total, q.total]
    norm_num

example (x : Positive) : 0 < (x : ℝ) := x.property
example (s : AnySimplex) : (∑ i, s.2.weight i) = 1 := s.2.total
example : LinearEvidence (fun x : ℝ => 3 * x) where
  add x y := by ring
  scale c x := by ring

/- 1. positive_square
Дано: (x : Positive)
Докажи: 0 < (x.val) ^ 2

-/
-- Моё прочтение:
-- Здесь напиши theorem positive_square с собственной сигнатурой.

/- 2. simplex_nonempty
Дано: (n : ℕ) (p : Standard n)
Докажи: n ≠ 0

-/
-- Моё прочтение:
-- Здесь напиши theorem simplex_nonempty с собственной сигнатурой.

/- 3. weighted_point
Дано: {n : ℕ} (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (p q : Standard n)
Построй объект типа: Standard n
Потребуй weight i = t * p.weight i + (1 - t) * q.weight i по определению (rfl).
-/
-- Моё прочтение:
-- Здесь напиши def weighted_point с собственной сигнатурой.

/- 4. linear_at_zero
Дано: (f : ℝ → ℝ) (h : LinearEvidence f)
Докажи: f 0 = 0

-/
-- Моё прочтение:
-- Здесь напиши theorem linear_at_zero с собственной сигнатурой.

end

/- Проверка по памяти. Закрой файл: чем отличаются (x : Positive), Standard n и AnySimplex? Восстанови ограничения на t; что ломается при t = 2? -/

end DrillLean.Structures.Lesson87
