import Mathlib

set_option autoImplicit false

namespace DrillLean.Basics.Lesson63

/-!
Урок 63. От абстрактных аксиом к оценкам

Цель: Вывести знаковые и метрические оценки из нужных классов.
Перед началом: Lessons58–62; кольцо с порядком и аксиомы расстояния.
Источник: Mathematics in Lean, 2.5 Proving Facts about Algebraic Structures.

В текущем mathlib упорядоченное кольцо задаётся отдельными классами
`[Ring R] [PartialOrder R] [IsStrictOrderedRing R]`. Знак множителя нельзя опускать.
`[MetricSpace X]` даёт расстояние `dist x y : ℝ`; треугольное неравенство не требует координат.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/



#check sub_nonneg
#check mul_le_mul_of_nonneg_right
#check dist_self
#check dist_comm
#check dist_triangle
#check dist_nonneg

example {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
    (a b : R) (h : a ≤ b) : 0 ≤ b-a := by
  exact sub_nonneg.mpr h
example {X : Type*} [MetricSpace X] (x y z : X) : dist x z - dist y z ≤ dist x y := by
  linarith [dist_triangle x y z]

/- 1. difference_order
Дано:
  {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R] (a b : R) (h : 0 ≤ b-a)
Докажи:
  a ≤ b

-/
-- Моё прочтение:
-- Здесь напиши theorem difference_order со своими параметрами и доказательством.

/- 2. multiply_bound
Дано:
  {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R] (a b c : R) (h : a ≤ b) (hc : 0 ≤ c)
Докажи:
  a*c ≤ b*c

-/
-- Моё прочтение:
-- Здесь напиши theorem multiply_bound со своими параметрами и доказательством.

/- 3. distance_nonnegative
Дано:
  {X : Type*} [MetricSpace X] (x y : X)
Докажи:
  0 ≤ dist x y
Выведи из dist_self, dist_comm, dist_triangle: это задача на аксиомы, поэтому готовый dist_nonneg не используй.
-/
-- Моё прочтение:
-- Здесь напиши theorem distance_nonnegative со своими параметрами и доказательством.

/- 4. distance_difference
Дано:
  {X : Type*} [MetricSpace X] (x y z : X)
Докажи:
  |dist x z - dist y z| ≤ dist x y
Итог: сравни с Lesson60.reverse_triangle и укажи, что заменило вычитание точек.
-/
-- Моё прочтение:
-- Здесь напиши theorem distance_difference со своими параметрами и доказательством.

/- Проверка по памяти.
Приведи численный контрпример multiply_bound без hc.
Через две недели восстанови distance_difference и Lesson58.inverse_three.
-/

end DrillLean.Basics.Lesson63
