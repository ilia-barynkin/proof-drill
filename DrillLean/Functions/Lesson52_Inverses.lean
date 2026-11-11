import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson52

variable {α β γ I : Type*}

/-!
Урок 52. Левая и правая обратные

Цель: связать обратимость с инъективностью и сюръективностью.
Перед началом: №43–45; №48 для связи с образами.

При f : α → β и g : β → α:
LeftInverse g f означает ∀ x, g (f x) = x.
RightInverse g f означает ∀ y, f (g y) = y.
В обоих названиях первой указана предполагаемая обратная g.
hl.injective даёт Injective f; hr.surjective даёт Surjective f.
Левая обратная сама по себе не обязана быть правой.
Основной результат — единственность обратной при наличии обеих сторон.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Function.LeftInverse
#check Function.RightInverse
#check Function.LeftInverse.injective
#check Function.RightInverse.surjective
#check Function.LeftInverse.comp_eq_id

example : LeftInverse (fun n : ℤ => n - 6) (fun n : ℤ => n + 6) := by
  intro n
  change n + 6 - 6 = n
  omega

example (f : α → β) (g : β → α) (hl : LeftInverse g f) : Injective f := by
  exact hl.injective

example (f : α → β) (g : β → α) (hr : RightInverse g f) : Surjective f := by
  exact hr.surjective

/- 1. left_inverse_as_composition

Дано:
  (f : α → β) (g : β → α) (hl : LeftInverse g f)
Докажи:
  g ∘ f = id
Повторение funext. Затем повтори через лемму.
-/
-- Моё прочтение:
-- Здесь напиши theorem left_inverse_as_composition с собственными параметрами и доказательством.

/- 2. two_sides_bijective

Дано:
  (f : α → β) (g : β → α) (hl : LeftInverse g f) (hr : RightInverse g f)
Докажи:
  Bijective f

-/
-- Моё прочтение:
-- Здесь напиши theorem two_sides_bijective с собственными параметрами и доказательством.

/- 3. surjective_upgrades_left

Дано:
  (f : α → β) (g : β → α) (hl : LeftInverse g f) (hf : Surjective f)
Докажи:
  RightInverse g f

-/
-- Моё прочтение:
-- Здесь напиши theorem surjective_upgrades_left с собственными параметрами и доказательством.

/- 4. inverse_unique

Дано:
  (f : α → β) (g h : β → α) (hg : LeftInverse g f) (hh : RightInverse h f)
Докажи:
  g = h

-/
-- Моё прочтение:
-- Здесь напиши theorem inverse_unique с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Выпиши обе композиции с id без перестановки f и g.
2. Какая сторона даёт Injective f, какая — Surjective f?
3. Вспомни №43.3 и №45.3 без чтения старых решений.
-/

end DrillLean.Functions.Lesson52
