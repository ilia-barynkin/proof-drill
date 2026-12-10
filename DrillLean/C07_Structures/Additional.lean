import Mathlib
import DrillLean.C07_Structures.Lesson089_Records
import DrillLean.C07_Structures.Lesson090_ProofFields
import DrillLean.C07_Structures.Lesson092_GaussianRing

set_option autoImplicit false

namespace DrillLean.C07_Structures.Additional

/-!
# Структуры. Дополнительные упражнения

Используй объекты из уроков 89, 90 и 92. После каждого задания запиши
свою формулировку `theorem` и доказательство.
-/

open DrillLean.C07_Structures.Lesson089 (Point)
open DrillLean.C07_Structures.Lesson090 (Standard LinearEvidence)
open DrillLean.C07_Structures.Lesson092 (GI)
open scoped BigOperators

/-! ## Геометрия целочисленной решётки -/

def turn (p : Point) : Point := ⟨-p.y, p.x⟩

def dot (p q : Point) : ℤ := p.x * q.x + p.y * q.y

/- 1. half_turn
Операция turn поворачивает точку p на четверть оборота. Докажи, что после
двух таких поворотов получается точка с координатами −p.x и −p.y.
-/

/- 2. length_zero
Для точки p докажи, что скалярный квадрат dot p p равен нулю тогда и
только тогда, когда p совпадает с началом координат ⟨0, 0⟩.
-/

/- 3. perpendicular_turn
Докажи, что для каждой точки p радиус-вектор p перпендикулярен своему
повороту turn p. Вырази перпендикулярность равенством скалярного произведения нулю.
-/

/- 4. turn_preserves_dot
Докажи, что одновременный поворот произвольных p и q на четверть оборота
сохраняет их скалярное произведение.
-/

/- 5. lattice_area_identity
Пусть p и q задают две стороны параллелограмма. Докажи тождество Лагранжа:
произведение их скалярных квадратов минус квадрат dot p q равно квадрату
ориентированной площади p.x * q.y − p.y * q.x.
-/

/-! ## Симплекс. Что следует из неотрицательности и суммы весов -/

/- 6. weight_at_most_one
Для p : Standard n и i : Fin n докажи, что вес p.weight i не превосходит единицы.
-/

/- 7. positive_coordinate
Для произвольной точки p : Standard n докажи, что существует индекс
со строго положительным весом.
-/

/- 8. mass_at_one_index
Пусть у p : Standard n вес в индексе i равен единице. Докажи, что
для каждого j, отличного от i, вес в j равен нулю.
-/

/- 9. binary_distribution
Пусть p и q принадлежат Standard 2 и имеют одинаковый вес в индексе 0.
Докажи равенство самих объектов p и q.
-/

/- 10. weighted_bounds
Пусть p : Standard n, а числа a, b : ℝ ограничивают все значения функции
u : Fin n → ℝ снизу и сверху соответственно. Докажи, что взвешенная сумма
∑ i, p.weight i * u i тоже лежит между a и b, включая границы.
-/

/-! ## Линейные функции на вещественной прямой -/

/- 11. value_determines_slope
Для f : ℝ → ℝ со свидетельством LinearEvidence f докажи, что
для каждого x значение f x равно x * f 1.
-/

/- 12. one_fixed_point
Пусть f : ℝ → ℝ удовлетворяет LinearEvidence f и оставляет на месте некоторое
ненулевое вещественное число. Докажи, что f равна тождественной функции.
-/

/- 13. evidence_for_composition
Для f, g : ℝ → ℝ даны LinearEvidence f и LinearEvidence g.
Докажи, что композиция g ∘ f также удовлетворяет LinearEvidence.
-/

/- 14. injectivity_from_slope
Для f : ℝ → ℝ со свойством LinearEvidence f докажи, что инъективность f
равносильна условию f 1 ≠ 0.
-/

/- 15. projections_of_the_line
Пусть f : ℝ → ℝ удовлетворяет LinearEvidence f и f (f x) = f x при всех x.
Докажи, что f равна либо постоянной нулевой функции, либо тождественной.
-/

/-! ## Сопряжение, норма и обратимость в гауссовых целых -/

/- 16. conjugate_product
Для z : GI докажи, что произведение z на сопряжённое z.conjugate
есть гауссово целое с координатами ⟨z.energy, 0⟩.
-/

/- 17. conjugate_respects_mul
Докажи для любых z, w : GI, что сопряжение произведения z * w
равно произведению сопряжённых.
-/

/- 18. parallelogram_identity
Для z, w : GI докажи закон параллелограмма: сумма энергий z + w и z − w
равна удвоенной сумме энергий z и w.
-/

/- 19. norm_one_points
Опиши все гауссовы целые с энергией 1. Докажи, что это в точности четыре
точки с координатами (1, 0), (−1, 0), (0, 1) и (0, −1).
-/

/- 20. gaussian_units
Для z : GI докажи, что обратимость в кольце (IsUnit z) равносильна
равенству z.energy = 1.
-/

end DrillLean.C07_Structures.Additional
