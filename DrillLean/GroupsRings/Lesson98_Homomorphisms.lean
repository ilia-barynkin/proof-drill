import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.GroupsRings.Lesson98

/-!
Урок 98. От операций к гомоморфизмам
Источник: Mathematics in Lean, C09 §9.1: monoids, groups, homomorphisms, equivalences.
Перед началом: Уроки о структурах, функциях и композиции.

`Monoid G` задаёт умножение, единицу и ассоциативность; `Group G` добавляет обратный.
Коммутативность не следует из `Group`. Аддитивные версии — `AddMonoid`, `AddGroup`.
`G →* H` — функция вместе с сохранением единицы и произведения; `G →+ H` —
аддитивный аналог. Lean автоматически превращает упакованное отображение в функцию.
`g.comp f` означает сначала f, затем g. `G ≃* H` — изоморфизм с обратной функцией.
Цель: перенести групповое выражение через гомоморфизм и восстановить элемент по изоморфизму.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check MonoidHom.map_mul
#check MonoidHom.map_inv
#check MulEquiv.ofBijective

variable {G H K : Type*} [Group G] [Group H] [Group K]
example (x y : G) : (x * y) * y⁻¹ = x := by group
example (f : G →* H) (x y : G) : f (x * y) = f x * f y := f.map_mul x y
noncomputable example (f : G →* H) (h : Function.Bijective f) : G ≃* H :=
  MulEquiv.ofBijective f h

/- 1. map_three

Дано и точная цель (включая все дополнительные условия):
  (f : G →* H) (x y z : G) : f (x * y * z) = f x * f y * f z

-/
-- Моё прочтение:
-- Здесь напиши theorem map_three с собственными параметрами и доказательством.

/- 2. map_conjugate

Дано и точная цель (включая все дополнительные условия):
  (f : G →* H) (x y : G) : f (x * y * x⁻¹) = f x * f y * (f x)⁻¹

-/
-- Моё прочтение:
-- Здесь напиши theorem map_conjugate с собственными параметрами и доказательством.

/- 3. composite_inverse

Дано и точная цель (включая все дополнительные условия):
  (f : G →* H) (g : H →* K) (x : G) : (g.comp f) x⁻¹ = (g (f x))⁻¹

-/
-- Моё прочтение:
-- Здесь напиши theorem composite_inverse с собственными параметрами и доказательством.

/- 4. recover_by_iso

Дано и точная цель (включая все дополнительные условия):
  (e : G ≃* H) (x y : G) (h : e x = e y) : x = y

-/
-- Моё прочтение:
-- Здесь напиши theorem recover_by_iso с собственными параметрами и доказательством.

/- Проверка по памяти.
Назови дополнительное условие для x*y=y*x. Вспомни порядок композиции из урока 43; через два дня повтори map_conjugate без примеров.
-/

end DrillLean.GroupsRings.Lesson98
