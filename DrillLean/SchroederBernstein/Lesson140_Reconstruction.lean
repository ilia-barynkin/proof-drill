import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.SchroederBernstein.Lesson140

/-!
Урок 140. Сборка доказательства Кантора–Бернштейна
Источник: Mathematics in Lean, 4.3 The Schröder–Bernstein theorem.

Предпосылки: №139. Определения повторены: файл компилируется отдельно.
В первых трёх заданиях работа идёт с конкретным candidate.
Первый контракт упаковывает свойства region из №139: это воспроизведение по памяти.
В доказательстве инъективности есть три математических случая: обе точки внутри,
обе снаружи, одна внутри. Последний исключается устойчивостью region под g ∘ f.
Для сюръективности разбирается g y ∈ region. Нулевой слой невозможен;
следующий слой даёт нужный x через Injective g.
Финальная задача снимает техническое [Nonempty β]: если β пуст, g и f
заставляют α быть пустым; иначе запускается подготовленная конструкция.
Можно пользоваться своими предыдущими заданиями. Не вызывай библиотечную
теорему Кантора–Бернштейна в этом уроке: цель — реконструкция её доказательства.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

#check Function.Bijective
#check Function.leftInverse_invFun
#check isEmpty_or_nonempty

noncomputable section
open Classical

def layer {α β : Type*} (f : α → β) (g : β → α) : ℕ → Set α
  | 0 => univ \ g '' univ
  | n + 1 => g '' (f '' layer f g n)

def region {α β : Type*} (f : α → β) (g : β → α) : Set α := ⋃ n, layer f g n

def candidate {α β : Type*} [Nonempty β] (f : α → β) (g : β → α) (x : α) : β :=
  if x ∈ region f g then f x else invFun g x

example {α β : Type*} [Nonempty β] (f : α → β) (g : β → α)
    {x : α} (hx : x ∉ region f g) : candidate f g x = invFun g x := by
  simp [candidate, hx]

example {α β : Type*} (f : α → β) (g : β → α) (y : β) :
    g y ∉ layer f g 0 := by
  intro h
  exact h.2 ⟨y, mem_univ y, rfl⟩

/- 1. outside_right_inverse
Дано:
  {α β : Type*} [Nonempty β] (f : α → β) (g : β → α) {x : α} (hx : x ∉ region f g)
Докажи:
  g (invFun g x) = x
Воспроизведи №139 без импортирования его решений.
-/
-- Моё прочтение:
-- Здесь напиши theorem outside_right_inverse и доказательство.

/- 2. candidate_injective
Дано:
  {α β : Type*} [Nonempty β] (f : α → β) (g : β → α) (hf : Injective f)
Докажи:
  Injective (candidate f g)

-/
-- Моё прочтение:
-- Здесь напиши theorem candidate_injective и доказательство.

/- 3. candidate_surjective
Дано:
  {α β : Type*} [Nonempty β] (f : α → β) (g : β → α) (hg : Injective g)
Докажи:
  Surjective (candidate f g)

-/
-- Моё прочтение:
-- Здесь напиши theorem candidate_surjective и доказательство.

/- 4. bernstein_reconstructed
Дано:
  {α β : Type*} {f : α → β} {g : β → α} (hf : Injective f) (hg : Injective g)
Докажи:
  ∃ h : α → β, Bijective h

-/
-- Моё прочтение:
-- Здесь напиши theorem bernstein_reconstructed и доказательство.

/- По памяти: Объясни смешанный случай инъективности без Lean. Зачем рассматривать n=0 отдельно в сюръективности? -/

end

end DrillLean.SchroederBernstein.Lesson140
