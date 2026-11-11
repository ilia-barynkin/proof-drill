import Mathlib

set_option autoImplicit false

namespace DrillLean.Structures.Lesson86

/-!
Урок 86. Данные, проекции и равенство записей
Источник: Mathematics in Lean, §7.1.
https://leanprover-community.github.io/mathematics_in_lean/C07_Structures.html

Цель: определить операции на точках и доказать их законы покоординатно.
Математика: пары чисел, сложение, умножение, распределительный закон.
Lean: def, rfl, rw; новая запись structure создаёт тип и конструктор.
⟨a, b⟩ заполняет поля по порядку; { x := a, y := b } — по имени.
Поле p.x — проекция. @[ext] создаёт лемму Point.ext: достаточно равенств полей.
Точка перед именем операции (p.add q) выбирает аргумент по типу.
После ext команда <;> применяет следующую тактику к каждой полученной цели.
dsimp вычисляет определения, ring доказывает полиномиальное тождество.
Здесь операции именованные: сама structure ещё не назначает нотацию +.

Сначала выполни примеры. Для каждого задания напиши своё прочтение условия,
затем собственную сигнатуру и доказательство/определение. Все условия указаны явно.
Автоматизация разрешена; не подменяй требуемую конструкцию другой с тем же типом.
Файлы независимы: незаконченные задания предыдущего урока не нужны для импорта.
-/

@[ext] structure Point where
  x : ℤ
  y : ℤ

namespace Point
def add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩
def scale (a : ℤ) (p : Point) : Point := ⟨a * p.x, a * p.y⟩
def swap (p : Point) : Point := ⟨p.y, p.x⟩
end Point

#check Point.mk
#check Point.ext
#check Point.add

example : ({ x := 7, y := -2 } : Point).y = -2 := rfl
example (p q : Point) : p.add q = q.add p := by
  ext <;> dsimp [Point.add] <;> ring
example (p : Point) : Point.mk p.x p.y = p := by
  cases p
  rfl

/- 1. add_assoc_coordinates
Дано: (p q r : Point)
Докажи: (p.add q).add r = p.add (q.add r)

-/
-- Моё прочтение:
-- Здесь напиши theorem add_assoc_coordinates с собственной сигнатурой.

/- 2. scale_distributes
Дано: (a : ℤ) (p q : Point)
Докажи: Point.scale a (p.add q) = (Point.scale a p).add (Point.scale a q)

-/
-- Моё прочтение:
-- Здесь напиши theorem scale_distributes с собственной сигнатурой.

/- 3. swap_twice
Дано: (p : Point)
Докажи: p.swap.swap = p

-/
-- Моё прочтение:
-- Здесь напиши theorem swap_twice с собственной сигнатурой.

/- 4. scale_composes
Дано: (a b : ℤ) (p : Point)
Докажи: Point.scale a (Point.scale b p) = Point.scale (a * b) p

-/
-- Моё прочтение:
-- Здесь напиши theorem scale_composes с собственной сигнатурой.

/- Проверка по памяти. Без экрана выпиши тип Point.ext; объясни, почему rfl не докажет коммутативность сложения переменных. -/

end DrillLean.Structures.Lesson86
