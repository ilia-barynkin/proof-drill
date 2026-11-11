import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.SchroederBernstein.Lesson138

/-!
Урок 138. Обратные функции и формулировка Кантора–Бернштейна
Источник: Mathematics in Lean, 4.3 The Schröder–Bernstein theorem.

Предпосылки: включение, образ, объединение; Injective, Surjective,
LeftInverse (№44–45,47,52–53 можно читать как мост, решение не предполагается).
Если есть инъекции f : α → β и g : β → α, существует биекция α → β.
Это не утверждает, что f или g сами сюръективны.
invFun g : α → β выбирает прообраз, когда он существует;
[Nonempty β] нужен для значения по умолчанию вне образа g.
leftInverse_invFun hg утверждает invFun g (g y) = y при Injective g.
invFun_eq требует существования прообраза конкретного x.
В этом уроке применяется готовая теорема; №139–140 реконструируют её доказательство.
Используем classical для выбора и проверки принадлежности произвольному множеству.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

#check Function.invFun
#check Function.invFun_eq
#check Function.leftInverse_invFun
#check Function.Embedding.schroeder_bernstein

noncomputable section
open Classical

example {α β : Type*} [Nonempty β] {g : β → α} (hg : Injective g) (y : β) :
    invFun g (g y) = y := leftInverse_invFun hg y

example {α β : Type*} [Nonempty β] (g : β → α) (x : α) (hx : x ∈ range g) :
    g (invFun g x) = x := invFun_eq hx

example : Injective (fun n : ℕ => n + 1) := by
  intro m n h
  change m + 1 = n + 1 at h
  omega

/- 1. inverse_injective
Дано:
  {α β : Type*} (f : α → β) (g : β → α) (h : LeftInverse g f)
Докажи:
  Injective f

-/
-- Моё прочтение:
-- Здесь напиши theorem inverse_injective и доказательство.

/- 2. inverse_on_image
Дано:
  {α β : Type*} [Nonempty β] (g : β → α) {x : α} (hx : x ∈ g '' univ)
Докажи:
  g (invFun g x) = x

-/
-- Моё прочтение:
-- Здесь напиши theorem inverse_on_image и доказательство.

/- 3. successor_not_surjective
Дано:
  (нет дополнительных параметров)
Докажи:
  ¬ Surjective (fun n : ℕ => n + 1)
Контрпример: инъекция не обязана быть биекцией даже из ℕ в ℕ.
-/
-- Моё прочтение:
-- Здесь напиши theorem successor_not_surjective и доказательство.

/- 4. bernstein_application
Дано:
  {α β : Type*} {f : α → β} {g : β → α} (hf : Injective f) (hg : Injective g)
Докажи:
  ∃ h : α → β, Bijective h
Здесь вызов библиотечной теоремы разрешён; в №140 финальная задача — другое учебное требование.
-/
-- Моё прочтение:
-- Здесь напиши theorem bernstein_application и доказательство.

/- По памяти: Чем g (invFun g x) = x отличается от invFun g (g y) = y? Где нужна инъективность? -/

end

end DrillLean.SchroederBernstein.Lesson138
