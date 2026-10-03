-- intro: цель-импликация или ∀
example (P Q : Prop) (hQ : Q) : P → Q := by
  intro hP
  exact hQ

example (A : Type) (P : A → Prop) (h : ∀ x : A, P x) :
    ∀ y : A, P y := by
  intro y
  exact h y


-- constructor: собрать конъюнкцию
example (P Q : Prop) (hP : P) (hQ : Q) : P ∧ Q := by
  constructor
  · exact hP
  · exact hQ


-- .1 / .2 и .left / .right: разобрать конъюнкцию
example (P Q : Prop) (h : P ∧ Q) : Q := by
  exact h.2

example (P Q : Prop) (h : P ∧ Q) : P := by
  exact h.left


-- apply: применить импликацию "назад к её аргументу"
example (P Q : Prop) (h : P → Q) (hP : P) : Q := by
  apply h
  exact hP


-- cases: разобрать дизъюнкцию
example (P Q R : Prop)
    (h : P ∨ Q)
    (hp : P → R)
    (hq : Q → R) : R := by
  cases h with
  | inl hP =>
      exact hp hP
  | inr hQ =>
      exact hq hQ


-- match: ещё одна форма разбора значения
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  exact match h with
  | And.intro hP hQ => And.intro hQ hP


-- Exists.intro: собрать существование
example (A : Type) (P : A → Prop)
    (a : A) (hPa : P a) :
    ∃ x : A, P x := by
  exact Exists.intro a hPa


-- cases для существования
example (A : Type) (P : A → Prop)
    (h : ∃ x : A, P x) :
    ∃ y : A, P y := by
  cases h with
  | intro x hx =>
      exact Exists.intro x hx


-- ↔: .1 слева направо, .2 справа налево
example (P Q : Prop) (h : P ↔ Q) (hP : P) : Q := by
  exact h.1 hP


-- rw: переписать по равенству
example (A : Type) (a b : A)
    (P : A → Prop)
    (hab : a = b)
    (hPa : P a) : P b := by
  rw [← hab]
  exact hPa


-- .symm: развернуть равенство
example (A : Type) (a b : A) (h : a = b) : b = a := by
  exact h.symm


-- unfold: раскрыть своё определение
def Both (P Q : Prop) : Prop :=
  P ∧ Q

example (P Q : Prop) (hP : P) (hQ : Q) : Both P Q := by
  unfold Both
  constructor
  · exact hP
  · exact hQ


-- ¬P — это по сути P → False
example (P : Prop) (hNotP : ¬ P) (hP : P) : False := by
  exact hNotP hP
