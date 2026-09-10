import Mathlib.Tactic.Find
import DrillLean.Basic
import DrillLean.Lesson1
import DrillLean.Lesson1_Practice

-- 1
example (P Q R : Prop)
    (h₁ : P → Q)
    (h₂ : Q → R) :
    P → R := by
    exact h₂ ∘ h₁

-- 2
example (P Q : Prop)
    (h : P ∧ Q) :
    Q ∧ P := by
    constructor
    · exact h.right
    · exact h.left


-- 3
example (P Q R : Prop)
    (h : P ∧ (Q ∧ R)) :
    (P ∧ Q) ∧ R := by
  constructor
  · constructor
    · exact h.left
    · exact h.right.1
  · exact h.right.2

∀

-- Дано:
--   либо P, либо Q;
--   из P следует R;
--   из Q следует R.
--
-- Нужно доказать R.
--
-- Идея задачи: рассмотреть обе возможные ситуации,
-- потому что в каждой из них R получается из соответствующей гипотезы.

example (P Q R : Prop)
    (h : P ∨ Q)
    (hp : P → R)
    (hq : Q → R) :
    R := by
    cases h with
    | inl h_l => exact hp h_l
    | inr h_r => exact hq h_r


-- 5
-- Дано:
--   P и Q — свойства объектов типа α;
--   a — некоторый объект типа α;
--   для любого x, если P x истинно, то Q x истинно;
--   для конкретного a известно P a.
--
-- Нужно доказать:
--   для этого же a истинно Q a.
--
-- То есть:
--   есть общее правило "P -> Q" для любого объекта
--   и известно, что a удовлетворяет P.
--   Нужно применить это правило именно к a.

example {α : Type}
    (P Q : α → Prop)
    (a : α)
    (h : ∀ x, P x → Q x)
    (ha : P a) :
    Q a := by
  let x := h a
  exact x ha


-- 6
-- Дано:
--   P — некоторое свойство объектов типа α;
--   a — конкретный объект типа α;
--   известно, что P a истинно.
--
-- Нужно доказать:
--   существует хотя бы один объект x типа α,
--   для которого P x истинно.
--
-- То есть у тебя уже есть конкретный пример такого объекта: a.

example {α : Type}
    (P : α → Prop)
    (a : α)
    (ha : P a) :
    ∃ x, P x := by
  exact Exists.intro a ha


-- 7
-- Дано:
--   если P истинно, то Q истинно;
--   Q ложно.
--
-- Нужно доказать:
--   P тоже ложно.
--
-- Идея:
--   если бы P было истинно, из него получилось бы Q,
--   но это противоречит тому, что Q ложно.

example (P Q : Prop)
    (h : P → Q)
    (hnq : ¬ Q) :
    ¬ P := by
  exact Not.imp hnq h



-- 8
-- Same a b по определению означает просто a = b.
--
-- Дано:
--   Same a b, то есть a = b.
--
-- Нужно доказать:
--   Same b a, то есть b = a.
--
-- Это просто симметричность равенства,
-- но цель записана через наше определение Same.

def Same {α : Type} (a b : α) : Prop :=
  a = b

example {α : Type}
    (a b : α)
    (h : Same a b) :
    Same b a := by
  exact (Eq.to_iff (congrArg (Same b) h)).mpr rfl
