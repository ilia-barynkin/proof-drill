import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson48

variable {α β γ I : Type*}


theorem exclude_dumbfuck
  (dumbfucks ok_people : Set α)
  (hdo : dumbfucks ∩ ok_people = ∅)
  (insert_dumbfuck: α -> α)
  (hbo : ∀ x: α, insert_dumbfuck x ∈ ok_people) :
  become_ok : fun x : α -> α =>
  intro x hx
  specialize hbo x
