import Mathlib

set_option autoImplicit false

namespace DrillLean.C07_Structures.Lesson090

/-!
Урок 90. Ограничения внутри данных: симплексы

Цель: строить объекты вместе с доказательствами ограничений на их данные.
Предпосылки: №89, конечные суммы, неотрицательность, арифметика ℝ.

Для n : ℕ тип Standard n описывает n неотрицательных весов с суммой 1.
Поле weight : Fin n → ℝ сопоставляет каждому индексу вес; Fin n содержит
индексы 0,…,n−1. Поля nonneg и total являются доказательствами свойств weight.
Поэтому при создании Standard n недостаточно выписать формулу весов:
нужно подтвердить её неотрицательность и правильную сумму.

Positive ниже — сокращённое имя для subtype {x : ℝ // 0 < x}.
Его элемент хранит число и доказательство положительности этого числа.
Приведение (x : ℝ) извлекает значение, x.property — доказательство ограничения.
AnySimplex использует зависимую пару Σ n, Standard n: сначала хранится размер,
затем объект, тип которого зависит от этого размера.

LinearEvidence f устроено иначе: f уже передана как параметр, а сама структура
имеет тип Prop и содержит только доказательства двух законов этой функции.
noncomputable section разрешает определения с операциями над ℝ,
для которых здесь не требуется исполняемая реализация точных вычислений.


Источник: Mathematics in Lean. Разбор и рисунки: README.md; опорные леммы: Cheatsheet.md.
В заданиях самостоятельно запиши сигнатуры theorem и доказательства.
-/

noncomputable section
open scoped BigOperators
-- weight — данные; nonneg i доказывает 0 ≤ weight i для каждого i;
-- total подтверждает сумму всех этих весов. Все поля относятся к одной функции weight.
structure Standard (n : ℕ) where
  weight : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : (∑ i, weight i) = 1

-- При фиксированной f поля add и scale подтверждают сохранение суммы
-- и умножения на произвольное действительное число. Это доказательство свойства f.
structure LinearEvidence (f : ℝ → ℝ) : Prop where
  add : ∀ x y, f (x + y) = f x + f y
  scale : ∀ c x, f (c * x) = c * f x

-- abbrev вводит сокращённое имя для указанного типа; никаких новых
-- свойств числа сверх условия 0 < x здесь не появляется.
abbrev Positive := {x : ℝ // 0 < x}
-- У s : AnySimplex первая компонента s.1 : ℕ,
-- а вторая s.2 : Standard s.1. Тип второй компоненты определяется первой.
abbrev AnySimplex := Σ n : ℕ, Standard n

-- Если значения двух элементов subtype равны, то равны и сами элементы.
-- Отдельно сравнивать доказательства ограничения не требуется.
#check Subtype.ext
-- Сумма попарных сумм равна сумме двух отдельных сумм
-- по одному и тому же конечному набору индексов.
#check Finset.sum_add_distrib
-- a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i.
-- Теорема распределяет один фиксированный множитель по всем слагаемым.
#check Finset.mul_sum

-- p и q имеют один размер n. Для нового объекта нужно заполнить
-- три поля: веса-средние, их неотрицательность и сумму 1.
def midpoint {n : ℕ} (p q : Standard n) : Standard n where
  -- В каждом индексе i берётся среднее соответствующих весов p и q.
  weight i := (p.weight i + q.weight i) / 2
  -- p.nonneg i и q.nonneg i доказывают неотрицательность двух числителей.
  -- add_nonneg даёт неотрицательность суммы; div_nonneg добавляет
  -- неотрицательность знаменателя 2, которую проверяет norm_num.
  nonneg i := div_nonneg (add_nonneg (p.nonneg i) (q.nonneg i)) (by norm_num)
  -- Цель для total — сумма средних весов равна 1.
  -- div_eq_mul_inv заменяет деление умножением на обратное; ← sum_mul
  -- выносит общий множитель 2⁻¹ за сумму. sum_add_distrib разделяет сумму,
  -- а p.total и q.total заменяют обе суммы на 1. norm_num проверяет (1+1)/2 = 1.
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, p.total, q.total]
    norm_num

-- Цель 0 < (x : ℝ) совпадает с условием, которое хранится в x.
-- Проекция x.property возвращает готовое доказательство именно о значении x.
example (x : Positive) : 0 < (x : ℝ) := x.property
-- Здесь индекс суммирования принадлежит Fin s.1. Второй компонент
-- s.2 : Standard s.1 хранит поле total о сумме собственных весов,
-- поэтому s.2.total имеет ровно требуемый тип.
example (s : AnySimplex) : (∑ i, s.2.weight i) = 1 := s.2.total
-- Функция заранее задана как x ↦ 3*x. Конструкция where заполняет
-- поля доказательства LinearEvidence: add требует 3*(x+y) = 3*x+3*y,
-- scale — 3*(c*x) = c*(3*x). ring доказывает оба полиномиальных тождества.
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

end DrillLean.C07_Structures.Lesson090
