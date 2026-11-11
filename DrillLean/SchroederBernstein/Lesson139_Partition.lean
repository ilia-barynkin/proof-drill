import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.SchroederBernstein.Lesson139

/-!
Урок 139. Слои и переключение между двумя инъекциями
Источник: Mathematics in Lean, 4.3 The Schröder–Bernstein theorem.

Предпосылки: №138; рекурсия по ℕ, mem_image, mem_iUnion, if/then/else.
Определения даны, чтобы сосредоточиться на свойствах:
layer 0 — точки α без прообраза под g;
layer (n+1) — g '' (f '' layer n); region — объединение всех слоёв.
candidate использует f внутри region и invFun g вне region.
Здесь [Nonempty β] нужен лишь candidate и invFun, а не layer или region.
Цель: проверить, что выбор обратной вне region действительно возвращает исходную точку.
Слои не предполагаются попарно непересекающимися: доказательству это не требуется.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

#check Set.mem_image
#check Set.mem_iUnion
#check Function.invFun_eq

noncomputable section
open Classical

def layer {α β : Type*} (f : α → β) (g : β → α) : ℕ → Set α
  | 0 => univ \ g '' univ
  | n + 1 => g '' (f '' layer f g n)

def region {α β : Type*} (f : α → β) (g : β → α) : Set α := ⋃ n, layer f g n

def candidate {α β : Type*} [Nonempty β] (f : α → β) (g : β → α) (x : α) : β :=
  if x ∈ region f g then f x else invFun g x

example {α β : Type*} (f : α → β) (g : β → α) (n : ℕ) :
    layer f g (n + 1) = g '' (f '' layer f g n) := rfl

example {α β : Type*} [Nonempty β] (f : α → β) (g : β → α)
    {x : α} (hx : x ∈ region f g) : candidate f g x = f x := by
  simp [candidate, hx]

/- 1. initial_layer
Дано:
  {α β : Type*} (f : α → β) (g : β → α) {x : α} (hx : x ∉ g '' univ)
Докажи:
  x ∈ region f g

-/
-- Моё прочтение:
-- Здесь напиши theorem initial_layer и доказательство.

/- 2. region_forward
Дано:
  {α β : Type*} (f : α → β) (g : β → α) {x : α} (hx : x ∈ region f g)
Докажи:
  g (f x) ∈ region f g

-/
-- Моё прочтение:
-- Здесь напиши theorem region_forward и доказательство.

/- 3. outside_has_preimage
Дано:
  {α β : Type*} (f : α → β) (g : β → α) {x : α} (hx : x ∉ region f g)
Докажи:
  ∃ y, g y = x

-/
-- Моё прочтение:
-- Здесь напиши theorem outside_has_preimage и доказательство.

/- 4. outside_right_inverse
Дано:
  {α β : Type*} [Nonempty β] (f : α → β) (g : β → α) {x : α} (hx : x ∉ region f g)
Докажи:
  g (invFun g x) = x

-/
-- Моё прочтение:
-- Здесь напиши theorem outside_right_inverse и доказательство.

/- По памяти: Нарисуй один переход x ↦ f x ↦ g (f x). Почему точка вне region обязательно лежит в образе g? -/

end

end DrillLean.SchroederBernstein.Lesson139
