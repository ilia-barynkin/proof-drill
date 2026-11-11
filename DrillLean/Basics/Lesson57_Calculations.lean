import Mathlib

set_option autoImplicit false

namespace DrillLean.Basics.Lesson57

/-!
Урок 57. Цепочка равенств

Цель: Доказать тождество, контролируя направление и место подстановки.
Перед началом: Introduction; раскрытие скобок в кольце.
Источник: Mathematics in Lean, 2.1 Calculating.

`rw [h]` заменяет левую часть h правой, `rw [← h]` — обратно.
`rw [h] at hx` меняет гипотезу. В `calc` каждая строка сообщает новое промежуточное выражение.
`nth_rw 2 [h]` выбирает второе совпадение. `ring` разрешён для рутинных тождеств.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/



#check mul_assoc
#check mul_comm
#check add_mul
#check mul_add
#check pow_two

example (a b c : ℝ) : (a + b) * c = c * a + c * b := by
  calc
    (a + b) * c = a * c + b * c := add_mul a b c
    _ = c * a + c * b := by rw [mul_comm a c, mul_comm b c]
example (a b c : ℝ) (h : c = a + b) : c * 2 = a * 2 + b * 2 := by
  rw [h, add_mul]

/- 1. move_factor
Дано:
  (a b c : ℝ)
Докажи:
  (a * b) * c = (c * a) * b

-/
-- Моё прочтение:
-- Здесь напиши theorem move_factor со своими параметрами и доказательством.

/- 2. replace_inside
Дано:
  (a b c d : ℝ) (h : a + b = c)
Докажи:
  d * (a + b) = d * c

-/
-- Моё прочтение:
-- Здесь напиши theorem replace_inside со своими параметрами и доказательством.

/- 3. square_shift
Дано:
  (x : ℝ)
Докажи:
  (x + 3)^2 = x^2 + 6*x + 9

-/
-- Моё прочтение:
-- Здесь напиши theorem square_shift со своими параметрами и доказательством.

/- 4. hypothesis_calculation
Дано:
  (a b c : ℝ) (h : c = 3*a + b) (hb : b = a)
Докажи:
  c = 4*a
В одном из заданий обязательно запиши содержательную цепочку `calc`: это цель урока.
-/
-- Моё прочтение:
-- Здесь напиши theorem hypothesis_calculation со своими параметрами и доказательством.

/- Проверка по памяти.
Почему `rw [mul_comm]` без аргументов иногда меняет не то произведение?
По памяти повтори Lesson56.reverse_equality.
-/

end DrillLean.Basics.Lesson57
