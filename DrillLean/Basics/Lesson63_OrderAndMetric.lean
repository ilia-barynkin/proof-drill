import Mathlib

set_option autoImplicit false

namespace DrillLean.Basics.Lesson63

/-!
Урок 63. От абстрактных аксиом к оценкам

Цель: Вывести знаковые и метрические оценки из нужных классов.
Перед началом: Lessons58–62; кольцо с порядком и аксиомы расстояния.
Источник: Mathematics in Lean, 2.5 Proving Facts about Algebraic Structures.

Операции и порядок на абстрактном типе задаются отдельными условиями.
В первом примере [Ring R] предоставляет кольцевые операции,
[PartialOrder R] — порядок, а [IsStrictOrderedRing R] — их согласованность.
Так можно применять свойства разности и знака, не выбирая R равным ℝ.
При умножении неравенства на число знак множителя остаётся существенным условием.

Во втором примере X — произвольный тип точек с [MetricSpace X].
Для x, y : X выражение dist x y имеет тип ℝ: расстояние между точками
является числом, хотя сами точки не обязаны быть числами или координатами.
Поэтому сначала применяют метрическую аксиому к точкам, а затем выполняют
арифметические действия с полученными вещественными расстояниями.

В комментариях знак ⊢ обозначает текущую цель — то, что ещё нужно доказать.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/
-- #check показывает тип объявления; эта команда не доказывает цель.
-- sub_nonneg выражает 0 ≤ a - b ↔ b ≤ a.
-- Её .mpr преобразует известное сравнение в неотрицательность разности.
#check sub_nonneg
-- Из b ≤ c и 0 ≤ a теорема даёт b * a ≤ c * a.
-- Второй аргумент подтверждает знак общего правого множителя.
#check mul_le_mul_of_nonneg_right
-- dist_self x доказывает dist x x = 0.
#check dist_self
-- dist_comm x y доказывает dist x y = dist y x.
#check dist_comm
-- dist_triangle x y z : dist x z ≤ dist x y + dist y z.
-- Промежуточная точка y задаёт путь, с которым сравнивается прямое расстояние.
#check dist_triangle
-- dist_nonneg доказывает 0 ≤ dist x y; точки выводятся из ожидаемого типа.
#check dist_nonneg

-- В первом примере дано h : a ≤ b; требуется неотрицательность b - a.
example {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
    (a b : R) (h : a ≤ b) : 0 ≤ b-a := by
  -- При подстановке b и a эквивалентность имеет вид 0 ≤ b - a ↔ a ≤ b.
  -- Направление .mpr принимает h и даёт левую часть — текущую цель.
  exact sub_nonneg.mpr h
-- Точки x, y, z заданы в произвольном метрическом пространстве.
-- Цель получается переносом dist y z из треугольной оценки.
example {X : Type*} [MetricSpace X] (x y z : X) : dist x z - dist y z ≤ dist x y := by
  -- Передаём оценку dist x z ≤ dist x y + dist y z.
  -- linarith вычитает числовую величину dist y z из обеих сторон.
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
