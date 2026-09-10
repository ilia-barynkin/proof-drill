-- intro: если цель A → B, вводим A как гипотезу
example (A B : Prop) (h : B) : A → B := by
  intro hA
  exact h


-- constructor: если цель A ∧ B, разбиваем её на две цели
example (A B : Prop) (hA : A) (hB : B) : A ∧ B := by
  constructor
  · exact hA
  · exact hB


-- .1 / .2: достать части из A ∧ B
example (A B : Prop) (h : A ∧ B) : B := by
  exact h.2

-- то же самое можно писать как .left / .right
example (A B : Prop) (h : A ∧ B) : A := by
  exact h.left


-- применение функции / импликации
example (A B : Prop) (f : A → B) (hA : A) : B := by
  exact f hA


-- apply: если f : A → B, а цель B,
-- Lean заменит цель B на цель A
example (A B : Prop) (f : A → B) (hA : A) : B := by
  apply f
  exact hA


-- cases для A ∨ B
example (A B C : Prop)
    (h : A ∨ B)
    (ha : A → C)
    (hb : B → C) : C := by
  cases h with
  | inl hA =>
      exact ha hA
  | inr hB =>
      exact hb hB


-- match: та же общая идея разбора значения,
-- только выражением
example (A B : Prop) (h : A ∧ B) : B := by
  exact match h with
  | And.intro hA hB => hB


-- ∃: указать конкретный объект и доказательство свойства
example (A : Type) (P : A → Prop)
    (a : A) (ha : P a) : ∃ x : A, P x := by
  exact Exists.intro a ha


-- ∀: гипотезу "для любого x" можно применить к конкретному x
example (A : Type) (P : A → Prop)
    (h : ∀ x : A, P x)
    (a : A) : P a := by
  exact h a


-- ↔: .1 идёт слева направо, .2 справа налево
example (A B : Prop) (h : A ↔ B) (hA : A) : B := by
  exact h.1 hA

example (A B : Prop) (h : A ↔ B) (hB : B) : A := by
  exact h.2 hB


-- rw: переписать одно равное выражение в другое
example (a b c : Nat)
    (hab : a = b)
    (hbc : b = c) : a = c := by
  rw [hab]
  exact hbc


-- .symm: развернуть равенство
example (A : Type) (a b : A) (h : a = b) : b = a := by
  exact h.symm


-- unfold: раскрыть собственное определение
def Twice (P : Prop) : Prop :=
  P ∧ P

example (P : Prop) (h : P) : Twice P := by
  unfold Twice
  constructor
  · exact h
  · exact h
