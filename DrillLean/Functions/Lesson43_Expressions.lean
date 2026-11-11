import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson43

variable {α β γ I : Type*}

/-!
Урок 43. Функции как выражения

Цель: свободно задавать функции и переходить между равенством функций и значений.
Перед началом: обычные ∀ и равенства; для этого урока серия Sets не обязательна.

fun x => ... строит функцию; f x применяет её к аргументу.
(g ∘ f) x разворачивается в g (f x). У g ∘ f первой работает f.
funext x переводит f = g в f x = g x.
congrFun h x применяет равенство функций h : f = g к x.
congrArg k h переносит равенство значений h : a = b через функцию k.
Результат урока — замена равных функций внутри композиции.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Function.comp_apply
#check funext
#check congrFun
#check congrArg

example (f : α → β) : (fun x => f x) = f := by
  funext x
  rfl

example (f g : α → β) (h : f = g) (x : α) : f x = g x := by
  exact congrFun h x

example (f : α → β) (a b : α) (h : a = b) : f a = f b := by
  exact congrArg f h

-- let определяет локальную функцию. change раскрывает композицию.
example (f : α → β) (g : β → γ) (x : α) : (g ∘ f) x = g (f x) := by
  let h : α → γ := fun a => g (f a)
  change h x = h x
  rfl

/- 1. function_from_values

Дано:
  (f g : α → β) (h : ∀ x, f x = g x)
Докажи:
  f = g

-/
-- Моё прочтение:
-- Здесь напиши theorem function_from_values с собственными параметрами и доказательством.

/- 2. compose_identity

Дано:
  (f : α → β)
Докажи:
  f ∘ (id : α → α) = f

-/
-- Моё прочтение:
-- Здесь напиши theorem compose_identity с собственными параметрами и доказательством.

/- 3. compose_congruence

Дано:
  (f g : α → β) (k : β → γ) (h : ∀ x, f x = g x)
Докажи:
  k ∘ f = k ∘ g

-/
-- Моё прочтение:
-- Здесь напиши theorem compose_congruence с собственными параметрами и доказательством.

/- 4. shift_cancel

Дано:
  Дополнительных параметров нет.
Докажи:
  (fun n : ℤ => n - 7) ∘ (fun n : ℤ => n + 7) = id

-/
-- Моё прочтение:
-- Здесь напиши theorem shift_cancel с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Восстанови типы funext, congrFun и congrArg на простом примере.
2. Какой тип у g ∘ f?
3. Как локально задать функцию через let?
-/

end DrillLean.Functions.Lesson43
