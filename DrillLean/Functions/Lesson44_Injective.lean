import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson44

variable {α β γ I : Type*}

/-!
Урок 44. Инъективность и сокращение

Цель: применять Injective и доказывать, когда композицию можно сократить.
Перед началом: №43.

Injective f разворачивается в ∀ ⦃a b⦄, f a = f b → a = b.
При hf : Injective f и h : f a = f b выражение hf h имеет тип a = b.
Для доказательства: intro a b h.
Для f : α → β и g : β → γ запись hg.comp hf доказывает
инъективность g ∘ f: внешняя функция слева.
Основной результат — из инъективности g ∘ f следует инъективность f.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Function.Injective
#check Function.Injective.comp
#check Function.Injective.of_comp

example : Injective (fun n : ℤ => n + 9) := by
  intro a b h
  dsimp at h
  omega

example (f : α → β) (g : β → γ) (hf : Injective f) (hg : Injective g) :
    Injective (g ∘ f) := by
  exact hg.comp hf

/- 1. equal_outputs

Дано:
  (f : α → β) (g h : γ → α) (hf : Injective f) (heq : f ∘ g = f ∘ h)
Докажи:
  g = h
Повторение №43.
-/
-- Моё прочтение:
-- Здесь напиши theorem equal_outputs с собственными параметрами и доказательством.

/- 2. scale_injective

Дано:
  Дополнительных параметров нет.
Докажи:
  Injective (fun n : ℤ => 3 * n)

-/
-- Моё прочтение:
-- Здесь напиши theorem scale_injective с собственными параметрами и доказательством.

/- 3. composite_forces_inner

Дано:
  (f : α → β) (g : β → γ) (h : Injective (g ∘ f))
Докажи:
  Injective f
Сначала по определению, затем найди короткую запись через опорную лемму.
-/
-- Моё прочтение:
-- Здесь напиши theorem composite_forces_inner с собственными параметрами и доказательством.

/- 4. constant_not_injective

Дано:
  Дополнительных параметров нет.
Докажи:
  ¬ Injective (fun _n : ℕ => (0 : ℕ))

-/
-- Моё прочтение:
-- Здесь напиши theorem constant_not_injective с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Что неявно в аргументах hf : Injective f?
2. В каком порядке написать .comp?
3. Можно ли в №3 заменить вывод на Injective g без новых условий?
-/

end DrillLean.Functions.Lesson44
