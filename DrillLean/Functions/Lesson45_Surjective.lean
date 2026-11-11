import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson45

variable {α β γ I : Type*}

/-!
Урок 45. Сюръективность и биективность

Цель: выбирать прообразы и собирать биективность из двух свойств.
Перед началом: №43–44.

Surjective f — это ∀ y, ∃ x, f x = y.
hf y предоставляет существование; rcases hf y with ⟨x, hx⟩ даёт свидетельство.
Bijective f — пара Injective f ∧ Surjective f.
Отрицая сюръективность, достаточно предъявить значение, у которого нет прообраза.
Основной результат — сюръективность композиции и её внешней функции.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Function.Surjective
#check Function.Bijective
#check Function.Surjective.comp
#check Function.Surjective.of_comp

example : Surjective (fun n : ℤ => n + 9) := by
  intro y
  refine ⟨y - 9, ?_⟩
  change y - 9 + 9 = y
  omega

example (f : α → β) (g : β → γ) (hf : Surjective f) (hg : Surjective g) :
    Surjective (g ∘ f) := by
  exact hg.comp hf

/- 1. shift_bijection

Дано:
  Дополнительных параметров нет.
Докажи:
  Bijective (fun n : ℤ => n + 4)
Повторение №44 и новый свидетель.
-/
-- Моё прочтение:
-- Здесь напиши theorem shift_bijection с собственными параметрами и доказательством.

/- 2. compose_surjections

Дано:
  (f : α → β) (g : β → γ) (hf : Surjective f) (hg : Surjective g)
Докажи:
  Surjective (g ∘ f)
В этом задании раскрой определения и выбери оба свидетеля; затем сравни с .comp.
-/
-- Моё прочтение:
-- Здесь напиши theorem compose_surjections с собственными параметрами и доказательством.

/- 3. composite_forces_outer

Дано:
  (f : α → β) (g : β → γ) (h : Surjective (g ∘ f))
Докажи:
  Surjective g

-/
-- Моё прочтение:
-- Здесь напиши theorem composite_forces_outer с собственными параметрами и доказательством.

/- 4. natural_shift_misses_zero

Дано:
  Дополнительных параметров нет.
Докажи:
  ¬ Surjective (fun n : ℕ => n + 4)

-/
-- Моё прочтение:
-- Здесь напиши theorem natural_shift_misses_zero с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Что меняется между сдвигом на ℤ и на ℕ?
2. Восстанови определения трёх свойств функции.
3. Сравни выводы №44.3 и №45.3.
-/

end DrillLean.Functions.Lesson45
