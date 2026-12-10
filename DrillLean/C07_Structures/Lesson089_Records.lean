import Mathlib

set_option autoImplicit false

namespace DrillLean.C07_Structures.Lesson089

/-!
Урок 89. Данные, проекции и равенство записей

Цель: построить тип точек и объяснить равенство операций через координаты.
Предпосылки: функции, равенства, целые числа, распределительный закон.

Команда structure Point вводит новый тип данных с двумя полями x и y типа ℤ.
Если p : Point, выражение p.x возвращает первую координату, p.y — вторую.
Это операции извлечения полей, называемые проекциями. Конструктор Point.mk
собирает точку из двух целых чисел; запись ⟨a,b⟩ подходит, когда ожидается Point.
Запись { x := a, y := b } задаёт те же поля явно по именам.

Имена Point.add, Point.scale и Point.swap ниже обозначают функции,
возвращающие новую точку. В p.add q запись с точкой подставляет p
как аргумент функции Point.add. Само наличие структуры и именованной add
ещё не задаёт для Point операцию со знаком +.

Атрибут @[ext] подготавливает правило равенства Point по равенствам его полей.
Тактика ext использует это правило и создаёт отдельные цели для координат.
После раскрытия определений остаются равенства целых чисел.
В записи tac₁ <;> tac₂ вторая тактика применяется к каждой цели первой;
это позволяет одинаково обработать обе координаты.

В комментариях знак ⊢ обозначает текущую цель; имена с типами показывают,
какие объекты и доказательства уже доступны.
Источник: Mathematics in Lean. Разбор и рисунки: README.md; опорные леммы: Cheatsheet.md.
В заданиях самостоятельно запиши сигнатуры theorem и доказательства.
-/

-- Поля x и y — данные. Каждый объект Point хранит по одному целому
-- значению для каждого поля; условие допустимости координат здесь не добавлено.
@[ext] structure Point where
  x : ℤ
  y : ℤ

namespace Point
-- Сложение строит Point: первая координата p.x+q.x, вторая p.y+q.y.
-- Угловые скобки заполняют поля в порядке x, затем y.
def add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩
-- Масштаб a : ℤ умножает обе координаты p; результат снова имеет тип Point.
def scale (a : ℤ) (p : Point) : Point := ⟨a * p.x, a * p.y⟩
-- Перестановка координат возвращает точку с x = p.y и y = p.x.
def swap (p : Point) : Point := ⟨p.y, p.x⟩
end Point

-- Конструктор имеет два аргумента ℤ и результат Point.
-- Это создание данных, а не доказательство равенства точек.
#check Point.mk
-- Правило равенства: если p.x = q.x и p.y = q.y, то p = q.
-- Его аргументы — доказательства равенств соответствующих полей.
#check Point.ext
-- Функция Point → Point → Point принимает две точки и возвращает их сумму.
#check Point.add

-- Цель извлекает y из явно созданной точки. Проекция вычисляется в -2,
-- поэтому обе стороны совпадают по определению и доказаны термом rfl.
example : ({ x := 7, y := -2 } : Point).y = -2 := rfl
-- Нужно равенство двух точек. ext создаёт равенства их x- и y-координат.
-- dsimp [Point.add] вычисляет проекции сумм, оставляя коммутативность
-- целочисленного сложения каждой пары координат. ring доказывает эти тождества.
example (p q : Point) : p.add q = q.add p := by
  ext <;> dsimp [Point.add] <;> ring
-- Слева точка заново собрана из координат p. cases p представляет
-- произвольную p её конструктором с двумя полями. После этого проекции
-- слева вычисляются, и rfl подтверждает совпадение с исходным конструктором.
example (p : Point) : Point.mk p.x p.y = p := by
  cases p
  rfl

/- 1. add_assoc_coordinates
Дано: (p q r : Point)
Докажи: (p.add q).add r = p.add (q.add r)

-/
-- Моё прочтение: от перемены слагаемых результат суммы векторов не меняется
-- Здесь напиши theorem add_assoc_coordinates с собственной сигнатурой.

theorem add_assoc_coordinates
  (p q r : Point):
  (p.add q).add r = p.add (q.add r) := by
  ext
  <;>
  dsimp [Point.add]
  <;>
  ring


/- 2. scale_distributes
Дано: (a : ℤ) (p q : Point)
Докажи: Point.scale a (p.add q) = (Point.scale a p).add (Point.scale a q)

-/
-- Моё прочтение: операция scale слева сохраняет операцию add
-- Здесь напиши theorem scale_distributes с собственной сигнатурой.

theorem scale_distributes
  (a : ℤ) (p q : Point) :
  Point.scale a (p.add q) = (Point.scale a p).add (Point.scale a q) := by
  ext <;>
  dsimp [Point.scale, Point.add]
  <;>
  ring

/- 3. swap_twice
Дано: (p : Point)
Докажи: p.swap.swap = p

-/
-- Моё прочтение: операция swap над результатом операции swap возвращает исходный элемент
-- Здесь напиши theorem swap_twice с собственной сигнатурой.

theorem swap_twice
  (p : Point) :
  p.swap.swap = p := by
  dsimp [Point.swap]

/- 4. scale_composes
Дано: (a b : ℤ) (p : Point)
Докажи: Point.scale a (Point.scale b p) = Point.scale (a * b) p

-/
-- Моё прочтение:
-- Здесь напиши theorem scale_composes с собственной сигнатурой.

theorem scale_composes
  (a b : ℤ)
  (p : Point) :
  Point.scale a (Point.scale b p) = Point.scale (a * b) p := by
  ext <;>
  dsimp [Point.scale]
  <;>
  ring


/- Проверка по памяти. Без экрана выпиши тип Point.ext; объясни, почему rfl не докажет коммутативность сложения переменных. -/

end DrillLean.C07_Structures.Lesson089
