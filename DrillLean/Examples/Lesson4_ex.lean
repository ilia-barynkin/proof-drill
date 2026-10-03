import Mathlib

-- intro: цель ∀ x, ... или A → B
example (A : Type) (P : A → Prop)
    (h : ∀ x, P x) :
    ∀ x, P x := by
  intro x
  exact h x


-- constructor: цель A ∧ B
example (A B : Prop)
    (ha : A) (hb : B) :
    A ∧ B := by
  constructor
  · exact ha
  · exact hb


-- .1 / .2 и .left / .right: части конъюнкции
example (A B : Prop)
    (h : A ∧ B) :
    B := by
  exact h.2


-- apply: применить правило и оставить его аргумент новой целью
example (A B : Prop)
    (hab : A → B)
    (ha : A) :
    B := by
  apply hab
  exact ha


-- цель ∃: предъявить конкретный объект
example (X : Type)
    (Good : X → Prop)
    (x : X)
    (hx : Good x) :
    ∃ y, Good y := by
  exact Exists.intro x hx


-- гипотеза ∃: достать объект и свойство про него
example (X : Type)
    (Good : X → Prop)
    (h : ∃ x, Good x) :
    ∃ y, Good y := by
  cases h with
  | intro x hx =>
      exact Exists.intro x hx


-- cases для A ∨ B
example (A B C : Prop)
    (h : A ∨ B)
    (ha : A → C)
    (hb : B → C) :
    C := by
  cases h with
  | inl hA => exact ha hA
  | inr hB => exact hb hB


-- match для A ∨ B
example (A B C : Prop)
    (h : A ∨ B)
    (ha : A → C)
    (hb : B → C) :
    C := by
  exact match h with
    | Or.inl hA => ha hA
    | Or.inr hB => hb hB


-- rw: переписать по равенству
example (a b c : ℝ)
    (hab : a = b)
    (hbc : b = c) :
    a = c := by
  rw [hab]
  exact hbc


-- .symm: развернуть равенство
example (a b : ℝ)
    (h : a = b) :
    b = a := by
  exact h.symm


-- unfold: раскрыть своё определение
def Nonnegative (x : ℝ) : Prop := x ≥ 0

example (x : ℝ)
    (h : x ≥ 0) :
    Nonnegative x := by
  unfold Nonnegative
  exact h



-- ∀ x, ...        → intro x

-- ∀ x > a, ...    → intro x hx
-- ∀ x ≥ a, ...    → intro x hx
-- ∀ x < a, ...    → intro x hx
-- ∀ x ≤ a, ...    → intro x hx
