import Mathlib

set_option autoImplicit false

namespace DrillLean.Basics.Lesson60

/-!
Урок 60. Минимум и абсолютная величина

Цель: Получить равенство двумя оценками и применить треугольное неравенство.
Перед началом: Lesson59; минимум, максимум, модуль.
Источник: Mathematics in Lean, 2.4 More on Order and Divisibility.

`le_antisymm` сводит равенство к двум неравенствам.
`le_min` требует обе верхние оценки; `max_le` — две оценки снизу для общей верхней границы.
`abs_add_le` оценивает модуль суммы. `abs_sub_comm` позволяет поменять точки местами.
`abs_le` переводит |x| ≤ r в пару оценок -r ≤ x и x ≤ r.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/



#check le_antisymm
#check le_min
#check min_le_left
#check max_le
#check abs_add_le
#check abs_sub_comm
#check abs_le

example (a b c : ℝ) (ha : c ≤ a) (hb : c ≤ b) : c ≤ min a b := by
  exact le_min ha hb
example (a b : ℝ) : |a + b| - |a| ≤ |b| := by
  linarith [abs_add_le a b]

/- 1. max_symmetry
Дано:
  (a b : ℝ)
Докажи:
  max a b = max b a
Для этой задачи восстанови доказательство через le_antisymm: тренируется определяющее свойство max.
-/
-- Моё прочтение:
-- Здесь напиши theorem max_symmetry со своими параметрами и доказательством.

/- 2. min_shift
Дано:
  (a b c : ℝ)
Докажи:
  min (a + c) (b + c) = min a b + c

-/
-- Моё прочтение:
-- Здесь напиши theorem min_shift со своими параметрами и доказательством.

/- 3. reverse_triangle
Дано:
  (a b : ℝ)
Докажи:
  |a| - |b| ≤ |a-b|

-/
-- Моё прочтение:
-- Здесь напиши theorem reverse_triangle со своими параметрами и доказательством.

/- 4. three_term_bound
Дано:
  (a b c : ℝ)
Докажи:
  |a+b+c| ≤ |a|+|b|+|c|

-/
-- Моё прочтение:
-- Здесь напиши theorem three_term_bound со своими параметрами и доказательством.

/- Проверка по памяти.
Сравни условия le_min и max_le. Восстанови reverse_triangle спустя неделю.
Не используй рисунок модуля вместо доказательства всех знаков.
-/

end DrillLean.Basics.Lesson60
