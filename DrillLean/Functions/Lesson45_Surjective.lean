import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson45

variable {α β γ I : Type*}

/-!
Урок 45. Сюръективность и биективность

Цель: выбирать прообразы и собирать биективность из двух свойств.
Перед началом: №43–44.

Пусть f : α → β — функция. Сюръективность требует, чтобы у каждого
значения y : β был хотя бы один прообраз x : α. Определение
Function.Surjective f раскрывается в ∀ y, ∃ x, f x = y.
Сначала y произволен, затем x можно выбрать с учётом этого y.

Если hf : Surjective f уже дано, то hf y имеет тип ∃ x, f x = y.
Разбор этого доказательства извлекает элемент x и равенство hx : f x = y.
Сам x — свидетель существования, hx подтверждает его пригодность.
При построении сюръективности надо сделать обратное: выбрать прообраз
и доказать, что функция действительно возвращает нужное y.

Function.Bijective f по определению объединяет Injective f ∧ Surjective f:
нужны и единственность прообразов, и их существование для всех значений.
Отдельно доказанная сюръективность не даёт инъективности.
Для композиции g ∘ f внешней является g; это определяет порядок
доказательств в применении Surjective.comp.

В комментариях знак ⊢ обозначает текущую цель — то, что ещё нужно доказать.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/
-- #check показывает тип объявления; эта команда не доказывает цель.
-- Surjective — определение свойства функции, возвращающее Prop.
-- Доказательство свойства содержит существование прообраза для каждого y.
#check Function.Surjective

-- Bijective f раскрывается в Injective f ∧ Surjective f.
-- У доказательства этой конъюнкции первая часть — инъективность, вторая — сюръективность.
#check Function.Bijective

-- Surjective.comp принимает hg : Surjective g и hf : Surjective f
-- и возвращает Surjective (g ∘ f). Аргументы относятся к внешней и внутренней функциям.
#check Function.Surjective.comp

-- Surjective.of_comp принимает сюръективность композиции
-- и даёт сюръективность её внешней функции.
#check Function.Surjective.of_comp

-- Нужно показать, что любой целый результат получается прибавлением 9.
example : Surjective (fun n : ℤ => n + 9) := by

  -- Вводим произвольный y : ℤ. Цель — ∃ x, (fun n : ℤ => n + 9) x = y.
  intro y

  -- Выбираем свидетель x := y - 9. refine строит доказательство
  -- существования частично: ?_ оставляет цель о значении функции на этом x.
  refine ⟨y - 9, ?_⟩

  -- Применение fun вычисляется подстановкой y - 9.
  -- change показывает получившееся равенство целых чисел.
  change y - 9 + 9 = y

  -- Целочисленная арифметика проверяет, что вычитание и прибавление 9
  -- возвращают y; тем самым подтверждается выбранный прообраз.
  omega

-- Даны сюръективности двух совместимых по типам функций.
example (f : α → β) (g : β → γ) (hf : Surjective f) (hg : Surjective g) :
    Surjective (g ∘ f) := by

  -- Теорема Surjective.comp принимает именно hg и hf
  -- и возвращает доказательство требуемой сюръективности g ∘ f.
  exact hg.comp hf

/- 1. shift_bijection

Дано:
  Дополнительных параметров нет.
Докажи:
  Bijective (fun n : ℤ => n + 4)
Повторение №44 и новый свидетель.
-/
-- Моё прочтение: Функция f(x) = x + 4 взаимно-однозначна.
-- Здесь напиши theorem shift_bijection с собственными параметрами и доказательством.

theorem shift_bijective : Bijective (fun n : ℤ => n + 4) := by
  set f := fun n : ℤ => n + 4
  unfold Bijective
  unfold Surjective
  unfold Injective
  constructor
  intro x y h
  unfold f at h
  linarith
  intro b
  set x : ℤ := b - 4
  apply Exists.intro x
  simp only [x]
  unfold f
  ring_nf

/- 2. compose_surjections

Дано:
  (f : α → β) (g : β → γ) (hf : Surjective f) (hg : Surjective g)
Докажи:
  Surjective (g ∘ f)
В этом задании раскрой определения и выбери оба свидетеля; затем сравни с .comp.
-/
-- Моё прочтение: Композиция сюръективных функций является сюръективной функцией.
-- Здесь напиши theorem compose_surjections с собственными параметрами и доказательством.

theorem compose_surjection_def
  (f : α -> β)
  (g : β -> γ)
  (hf : Surjective f)
  (hg : Surjective g) :
  Surjective (g ∘ f) := by
  unfold Surjective at *
  intro x
  specialize hg x
  obtain ⟨b, hga⟩ := hg
  specialize hf b
  obtain ⟨a, hfa⟩ := hf
  apply Exists.intro a
  simp only [comp]
  simp only [hfa]
  exact hga

theorem compose_surjection
  (f : α -> β)
  (g : β -> γ)
  (hf : Surjective f)
  (hg : Surjective g) :
  Surjective (g ∘ f) := by
  exact Surjective.comp hg hf

/- 3. composite_forces_outer

Дано:
  (f : α → β) (g : β → γ) (h : Surjective (g ∘ f))
Докажи:
  Surjective g

-/
-- Моё прочтение: Если композиция функций I и II сюръективна, то функция I является сюръективной.
-- Здесь напиши theorem composite_forces_outer с собственными параметрами и доказательством.

theorem composite_forces_outer_def
  (f : α -> β)
  (g : β -> γ)
  (h : Surjective (g ∘ f)) :
  Surjective g := by
  unfold Surjective at *
  intro b
  specialize h b
  obtain ⟨a, h⟩ := h
  simp [comp] at h
  set w := f a
  apply Exists.intro w
  exact h

theorem composite_forces_outer
  (f : α -> β)
  (g : β -> γ)
  (h : Surjective (g ∘ f)) :
  Surjective g := by
  exact Surjective.of_comp h

/- 4. natural_shift_misses_zero

Дано:
  Дополнительных параметров нет.
Докажи:
  ¬ Surjective (fun n : ℕ => n + 4)

-/
-- Моё прочтение:
-- Здесь напиши theorem natural_shift_misses_zero с собственными параметрами и доказательством.

theorem natural_shift_misses_zero : ¬ Surjective (fun n : ℕ => n + 4) := by
  intro h
  unfold Surjective at h
  dsimp at h
  specialize h 1
  obtain ⟨a, h⟩ := h
  linarith

/- Проверка по памяти (закрой опорные имена и примеры).
1. Что меняется между сдвигом на ℤ и на ℕ?
На ℤ операция сюръективна, на ℕ нет.
2. Восстанови определения трёх свойств функции.
Инъективность - одинаковые аргументы дают одинаковые значения функции
∀ a b, a = b -> f a = f b
Сюръективность - для каждого значения f x есть отвечающее ему значение аргумента x
∀ y, ∃ x, f x = y
Биективность - каждому элементу из прообраза при отображении соответствует ровно один элемент образа.
∀ a b, a = b -> f a = f b ^ ∀ y, ∃ x, f x = y
3. Сравни выводы №44.3 и №45.3.
-/

end DrillLean.Functions.Lesson45
