import Mathlib

set_option autoImplicit false

namespace DrillLean.Logic.Lesson69

/-!
Урок 69. Альтернативы и разбор случаев

Цель: Строить дизъюнкцию и доказывать утверждение во всех её ветвях.
Перед началом: Lesson68; линейный порядок, разложение разности квадратов.
Источник: Mathematics in Lean, 3.5 Disjunction.

`left`/`right` выбирают ветвь цели P ∨ Q; `rcases h with hp | hq` требует обработать обе возможности.
`by_cases h : P` даёт P и ¬P. `lt_trichotomy x 0` даёт три случая.
`mul_eq_zero.mp` превращает нулевое произведение в альтернативу в области целостности.
`abs_of_nonneg` и `abs_of_neg` раскрывают модуль при известном знаке.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/



#check Or.inl
#check Or.inr
#check le_or_gt
#check lt_trichotomy
#check mul_eq_zero
#check abs_of_nonneg
#check abs_of_neg

example (x : ℝ) : x ≤ 0 ∨ 0 ≤ x := by
  exact le_total x 0
example (P Q R : Prop) (h : P ∨ Q) (hp : P → R) (hq : Q → R) : R := by
  rcases h with hP | hQ
  · exact hp hP
  · exact hq hQ

/- 1. absolute_alternative
Дано:
  (a b : ℝ) (h : a < |b|)
Докажи:
  a < b ∨ a < -b

-/
-- Моё прочтение:
-- Здесь напиши theorem absolute_alternative со своими параметрами и доказательством.

/- 2. square_nine
Дано:
  (x : ℝ) (h : x^2=9)
Докажи:
  x=3 ∨ x= -3

-/
-- Моё прочтение:
-- Здесь напиши theorem square_nine со своими параметрами и доказательством.

/- 3. representation_nonnegative
Дано:
  (z : ℝ) (h : ∃ x y : ℝ, z=x^2+y^2 ∨ z=x^2+y^2+2)
Докажи:
  0 ≤ z

-/
-- Моё прочтение:
-- Здесь напиши theorem representation_nonnegative со своими параметрами и доказательством.

/- 4. implication_as_or
Дано:
  (P Q : Prop)
Докажи:
  (P → Q) ↔ ¬P ∨ Q
Итог: укажи, в каком направлении понадобился классический разбор случаев.
-/
-- Моё прочтение:
-- Здесь напиши theorem implication_as_or со своими параметрами и доказательством.

/- Проверка по памяти.
Почему выбор одной ветви цели отличается от разбора гипотезы?
Через неделю восстанови Lesson67.not_forall_witness и square_nine.
-/

end DrillLean.Logic.Lesson69
