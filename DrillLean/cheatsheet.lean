import Mathlib

open Set Function

-- sets
--
-- membership
-- mem_ofPred_eq                  :(x ∈ {y | p y}) = p x
-- subset_def                     :(s ⊆ t) = ∀ x ∈ s, x ∈ t
-- mem_inter_iff                  (x : α) (a b : Set α) : x ∈ a ∩ b ↔ x ∈ a ∧ x ∈ b
-- Subset.trans                   (ab : a ⊆ b) (bc : b ⊆ c) : a ⊆ c
-- inter_subset_left              :s ∩ t ⊆ s
-- mem_of_eq_of_mem               (hx : x = y) (h : y ∈ s) : x ∈ s
-- mem_of_subset_of_mem           (h : s₁ ⊆ s₂) : a ∈ s₁ → a ∈ s₂
--
-- algebra
-- ext                            (h : ∀ (x : α), x ∈ a ↔ x ∈ b) : a = b
-- Subset.antisymm                (h₁ : a ⊆ b) (h₂ : b ⊆ a) : a = b
-- mem_union                      (x : α) (a b : Set α) : x ∈ a ∪ b ↔ x ∈ a ∨ x ∈ b
-- union_subset_iff               s ∪ t ⊆ u ↔ s ⊆ u ∧ t ⊆ u
-- union_comm                     (a b : Set α) : a ∪ b = b ∪ a
-- union_inter_distrib_left       s t u : Set α) : s ∪ t ∩ u = (s ∪ t) ∩ (s ∪ u)
--
-- difference
-- mem_sdiff                      (x : α) : x ∈ s \ t ↔ x ∈ s ∧ x ∉ t
-- mem_compl_iff                  (s : Set α) (x : α) : x ∈ sᶜ ↔ x ∉ s
-- sdiff_eq                       (s t : Set α) : s \ t = s ∩ tᶜ
-- compl_union                    (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ
-- compl_inter_self               (s : Set α) : sᶜ ∩ s = ∅
--
-- quantifiers
--protected def Set.Nonempty.{u}  : {α : Type u} → Set α → Prop := fun {α} s => ∃ x, x ∈ s
-- nonempty_of_mem                (h : x ∈ s) : s.Nonempty
-- mem_singleton_iff              : a ∈ {b} ↔ a = b
-- mem_insert_iff                 : x ∈ insert a s ↔ x = a ∨ x ∈ s
-- singleton_subset_iff           : {a} ⊆ s ↔ a ∈ s
