import Mathlib

set_option autoImplicit false

namespace DrillLean.Basics.Lesson58

/-!
Урок 58. Тождества и предпосылки структуры

Цель: Различать доказательства в Ring, CommRing, AddGroup и Group.
Перед началом: Lesson57; ассоциативность, обратный элемент, понятие кольца.
Источник: Mathematics in Lean, 2.2 Proving Identities in Algebraic Structures.

`{R : Type*} [Ring R]` даёт произвольное кольцо, без коммутативности умножения.
`[CommRing R]` добавляет коммутативность; `[Group G]` даёт умножение и обратные.
`namespace` отделяет имена; локальное имя не переопределяет библиотечную лемму вне namespace.
`have` вводит промежуточный факт; `apply` меняет цель на предпосылки теоремы.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/



#check sub_eq_add_neg
#check add_left_cancel
#check neg_add_cancel
#check mul_inv_rev

example {R : Type*} [Ring R] (a b : R) : a * (b + 1) = a * b + a := by
  rw [mul_add, mul_one]
example {G : Type*} [Group G] (a b : G) : a⁻¹ * (a * b) = b := by
  rw [← mul_assoc, inv_mul_cancel, one_mul]

/- 1. cancel_left
Дано:
  {A : Type*} [AddGroup A] (a b c : A) (h : a + b = a + c)
Докажи:
  b = c

-/
-- Моё прочтение:
-- Здесь напиши theorem cancel_left со своими параметрами и доказательством.

/- 2. negative_difference
Дано:
  {R : Type*} [Ring R] (a b : R)
Докажи:
  -(a - b) = b - a

-/
-- Моё прочтение:
-- Здесь напиши theorem negative_difference со своими параметрами и доказательством.

/- 3. inverse_three
Дано:
  {G : Type*} [Group G] (a b c : G)
Докажи:
  (a * b * c)⁻¹ = c⁻¹ * (b⁻¹ * a⁻¹)

-/
-- Моё прочтение:
-- Здесь напиши theorem inverse_three со своими параметрами и доказательством.

/- 4. difference_squares
Дано:
  {R : Type*} [CommRing R] (a b : R)
Докажи:
  (a - b) * (a + b) = a^2 - b^2
Объясни, где нужна коммутативность умножения; она не следует из Ring.
-/
-- Моё прочтение:
-- Здесь напиши theorem difference_squares со своими параметрами и доказательством.

/- Проверка по памяти.
Напиши тип `mul_inv_rev` и порядок обратных.
Через день повтори Lesson57.replace_inside в произвольном Ring.
-/

end DrillLean.Basics.Lesson58
