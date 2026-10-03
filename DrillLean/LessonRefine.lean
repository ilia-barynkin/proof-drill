import Mathlib
set_option autoImplicit false

example
    (P Q : Prop)
    (hP : P)
    (hQ : Q) :
    P ∧ Q := by
    refine ⟨hP, hQ⟩

example :
    ∃ n : ℕ, n = 7 := by
    refine ⟨7, ?_⟩
    rfl

example
    (P Q : Prop)
    (h : P → Q)
    (hP : P) :
    Q := by
    refine h ?_
    apply hP
