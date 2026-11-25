import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson44

variable {α β γ I : Type*}

/-!
Урок 44. Инъективность и сокращение

Цель: применять Injective и доказывать, когда композицию можно сократить.
Перед началом: №43.

Пусть f : α → β — функция. Инъективность означает, что одинаковые значения
могут получиться только на одинаковых аргументах. Function.Injective —
определение этого свойства; Injective f — утверждение, а hf : Injective f —
его доказательство. Благодаря open Function полное имя можно сокращать.

По определению Injective f раскрывается в ∀ ⦃a b⦄, f a = f b → a = b.
При использовании hf элементы a и b неявны: если h : f a = f b,
то hf h : a = b, и Lean восстанавливает аргументы из типа h.
При доказательстве свойства, наоборот, intro a b h вводит произвольные
аргументы и предполагает равенство их значений; целью становится a = b.

Для композиции g ∘ f сначала применяется f, затем g. Поэтому в теореме
Injective.comp первым передаётся доказательство инъективности внешней g,
вторым — внутренней f. Условия на функции и вывод о композиции следует
читать отдельно: похожие имена теорем могут выражать разные направления.

В комментариях знак ⊢ обозначает текущую цель — то, что ещё нужно доказать.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/
-- #check показывает тип объявления; эта команда не доказывает цель.
-- Function.Injective принимает функцию и возвращает Prop.
-- Это определение свойства, а не теорема, что любая функция инъективна.
#check Function.Injective

-- Для hf : Injective f и hg : Injective g применение hg.comp hf
-- даёт Injective (g ∘ f). Явные аргументы — два доказательства свойств.
#check' Function.Injective.comp

-- Function.Injective.of_comp принимает инъективность композиции
-- и даёт инъективность её внутренней функции. Инъективность внешней
-- на всей области определения из этой предпосылки не утверждается.
#check' Function.Injective.of_comp

-- Нужно доказать инъективность конкретной функции на целых числах.
example : Injective (fun n : ℤ => n + 9) := by

  -- Вводим a, b : ℤ и h — равенство значений функции на a и b.
  -- Текущая цель: ⊢ a = b.
  intro a b h

  -- Вычисляем применения fun в типе h. Получаем h : a + 9 = b + 9;
  -- цель a = b не меняется.
  dsimp at h

  -- Из равенства a + 9 = b + 9 целочисленная арифметика выводит a = b,
  -- сокращая одинаковое добавленное число.
  omega

-- Теперь функции произвольны, но даны доказательства обеих инъективностей.
example (f : α → β) (g : β → γ) (hf : Injective f) (hg : Injective g) :
    Injective (g ∘ f) := by

  -- hg относится к внешней g, hf — к внутренней f.
  -- Injective.comp с этими аргументами доказывает ровно Injective (g ∘ f).
  exact hg.comp hf

/- 1. equal_outputs

Дано:
  (f : α → β) (g h : γ → α) (hf : Injective f) (heq : f ∘ g = f ∘ h)
Докажи:
  g = h
Повторение №43.
-/
-- Моё прочтение: При равенстве композиций инъективной функции I с функциями II и III соответственно, функции II и III равны между собой.
-- Здесь напиши theorem equal_outputs с собственными параметрами и доказательством.

theorem equal_outputs
  (f : α -> β)
  (g h : γ -> α)
  (hf : Injective f)
  (heq : f ∘ g = f ∘ h):
  g = h := by
  unfold Injective at hf
  ext x
  apply hf
  replace heq := congrFun heq
  specialize heq x
  simp only [comp_apply] at heq
  exact heq

/- 2. scale_injective

Дано:
  Дополнительных параметров нет.
Докажи:
  Injective (fun n : ℤ => 3 * n)

-/
-- Моё прочтение: функция f(x) = 3 * x, где x ∈ множеству целых чисел, инъективна.
-- Здесь напиши theorem scale_injective с собственными параметрами и доказательством.

theorem scale_injective:
  Injective (fun n : ℤ => 3 * n) := by
  unfold Injective
  intro a b h
  linarith

/- 3. composite_forces_inner

Дано:
  (f : α → β) (g : β → γ) (h : Injective (g ∘ f))
Докажи:
  Injective f
Сначала по определению, затем найди короткую запись через опорную лемму.
-/
-- Моё прочтение: Если композиция функций I и II инъективна и область значений II - это область определения I, то II инъективна.
-- Здесь напиши theorem composite_forces_inner с собственными параметрами и доказательством.

theorem composite_forces_inner_by_def
  (f : α -> β)
  (g : β -> γ)
  (h : Injective (g ∘ f)) :
  Injective f := by
  unfold Injective at *
  intro a₁ a₂ ha
  replace h := @h a₁ a₂
  simp only [comp_def] at h
  rw [ha] at h
  exact h rfl


theorem composite_forces_inner
  (f : α -> β)
  (g : β -> γ)
  (h : Injective (g ∘ f)) :
  Injective f := by
  exact Injective.of_comp h

/- 4. constant_not_injective

Дано:
  Дополнительных параметров нет.
Докажи:
  ¬ Injective (fun _n : ℕ => (0 : ℕ))

-/
-- Моё прочтение: Если значение функции от любого аргумента равно 0, она не инъективна.
-- Здесь напиши theorem constant_not_injective с собственными параметрами и доказательством.

theorem constant_not_injective:
  (¬ Injective (fun _n : ℕ => (0 : ℕ))) := by
  unfold Injective
  intro h
  dsimp at h
  set hz : 0 = 0 := by ring_nf
  set a := 1
  set b := 2
  replace h := @h a b hz
  simp only [a, b] at h
  linarith


/- Проверка по памяти (закрой опорные имена и примеры).
1. Что неявно в аргументах hf : Injective f?
2. В каком порядке написать .comp?
*-3. Можно ли в №3 заменить вывод на Injective g без новых условий?
-/

end DrillLean.Functions.Lesson44
