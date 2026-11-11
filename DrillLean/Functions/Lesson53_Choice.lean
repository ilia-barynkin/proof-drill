import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson53

variable {α β γ I : Type*}

/-!
Урок 53. Построение обратной через выбор

Цель: пользоваться спецификацией невычислимого выбора и отделять её от определения.
Перед началом: №44–45, 52.

Classical.choose h выбирает свидетель из h : ∃ x, P x.
Classical.choose_spec h доказывает P (Classical.choose h).
noncomputable def допускает выбор без алгоритма вычисления.
[Inhabited α] предоставляет default : α — значение для отсутствующего прообраза.
Это дополнительное условие нужно нашей общей конструкции, а не определению
инъективности или сюръективности.
if h : ... then ... else ... позволяет использовать h в соответствующей ветви.
Далее работай со спецификацией chosenInverse_spec: повторно раскрывать if не нужно.
Основной результат — точные критерии левой и правой обратимости конструкции.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Classical.choose
#check Classical.choose_spec
#check Function.LeftInverse.injective
#check Function.RightInverse.surjective

noncomputable def selectWitness (P : α → Prop) (h : ∃ x, P x) : α :=
  Classical.choose h

example (P : α → Prop) (h : ∃ x, P x) : P (selectWitness P h) := by
  exact Classical.choose_spec h

noncomputable def chosenInverse [Inhabited α] (f : α → β) (y : β) : α := by
  classical
  exact if h : ∃ x, f x = y then Classical.choose h else default

-- Спецификация: здесь уже есть свидетель существования прообраза.
theorem chosenInverse_spec [Inhabited α] (f : α → β) (y : β)
    (hy : ∃ x, f x = y) : f (chosenInverse f y) = y := by
  classical
  simp only [chosenInverse, dite_eq_left hy]
  exact Classical.choose_spec hy

/- 1. chosen_is_left

Дано:
  [Inhabited α] (f : α → β) (hf : Injective f)
Докажи:
  LeftInverse (chosenInverse f) f

-/
-- Моё прочтение:
-- Здесь напиши theorem chosen_is_left с собственными параметрами и доказательством.

/- 2. chosen_is_right

Дано:
  [Inhabited α] (f : α → β) (hf : Surjective f)
Докажи:
  RightInverse (chosenInverse f) f

-/
-- Моё прочтение:
-- Здесь напиши theorem chosen_is_right с собственными параметрами и доказательством.

/- 3. left_exactly_when_injective

Дано:
  [Inhabited α] (f : α → β)
Докажи:
  LeftInverse (chosenInverse f) f ↔ Injective f
Используй №1 и результат предыдущего урока.
-/
-- Моё прочтение:
-- Здесь напиши theorem left_exactly_when_injective с собственными параметрами и доказательством.

/- 4. right_exactly_when_surjective

Дано:
  [Inhabited α] (f : α → β)
Докажи:
  RightInverse (chosenInverse f) f ↔ Surjective f

-/
-- Моё прочтение:
-- Здесь напиши theorem right_exactly_when_surjective с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Как различаются типы choose h и choose_spec h?
2. Зачем здесь Inhabited и noncomputable?
3. Может ли выбранный прообраз существовать у каждого y для несюръективной f?
-/

end DrillLean.Functions.Lesson53
