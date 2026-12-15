import Mathlib

open Set Function

-- !!!
-- subst
-- assume

-- sets
--
-- membership
-- mem_ofPred_eq                  :(x ∈ {y | p y}) = p x
-- subset_def                     :(s ⊆ t) = ∀ x ∈ s, x ∈ t
-- mem_inter_iff                  (x : α) (a b : Set α) : x ∈ a ∩ b ↔ x ∈ a ∧ x ∈ b
-- Subset.trans                   (ab : a ⊆ b) (bc : b ⊆ c) : a ⊆ c
-- inter_subset_left              :s ∩ t ⊆ s
-- inter_eq_left                  : s ∩ t = s ↔ s ⊆ t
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
--
-- indexed
-- mem_iUnion                     : x ∈ ⋃ i, s i ↔ ∃ i, x ∈ s i
-- mem_iInter                     : x ∈ ⋂ i, s i ↔ ∀ (i : ι), x ∈ s i
-- iUnion_subset                  (h : ∀ (i : ι), s i ⊆ t) : ⋃ i, s i ⊆ t
-- iInter_subset                  (s : ι → Set β) (i : ι) : ⋂ i, s i ⊆ s i
--
-- bounded families
-- mem_iUnion₂                    : x ∈ ⋃ i, ⋃ j, s i j ↔ ∃ i j, x ∈ s i j
-- mem_iInter₂                    : x ∈ ⋂ i, ⋂ j, s i j ↔ ∀ (i : ι) (j : κ i), x ∈ s i j
-- exists_prop                    : (∃ (_ : a), b) ↔ a ∧ b
--
-- collections
-- mem_sUnion                     : x ∈ ⋃₀ S ↔ ∃ t ∈ S, x ∈ t
-- mem_sInter                     : x ∈ ⋂₀ S ↔ ∀ t ∈ S, x ∈ t
-- sUnion_eq_biUnion              : ⋃₀ s = ⋃ i ∈ s, i
-- sInter_eq_biInter              : ⋂₀ s = ⋂ i ∈ s, i
--
-- functions ----------------------------------------------------------------------------------
--
-- expressions
-- comp_apply                     : (f ∘ g) x = f (g x)
-- funext                         (h : ∀ (x : α), f x = g x) : f = g
-- congrFun                       (h : f = g) (a : α) : f a = g a
-- congrArg                       (f : α → β) (h : a₁ = a₂) : f a₁ = f a₂
--
-- injective
--
-- Injective (f : α → β)         : Prop
-- Injective.comp                (hg : Injective g) (hf : Injective f) : Injective (g ∘ f)
-- Injective.of_comp             (I : Injective (f ∘ g)) : Injective g
--
-- surjectiive & bijective
--
-- Function.Surjective           Surjective (f : α → β) : Prop
-- Function.Bijective            Bijective (f : α → β) : Prop
-- Surjective.comp               (hg : Surjective g) (hf : Surjective f) : Surjective (g ∘ f)
-- Surjective.of_comp            (S : Surjective (f ∘ g)) : Surjective f
--
-- preimage
--
-- mem_preimage                  : a ∈ f ⁻¹' s ↔ f a ∈ s
-- preimage_inter                : f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t
-- preimage_union                : f ⁻¹' (s ∪ t) = f ⁻¹' s ∪ f ⁻¹' t
-- preimage_comp                 : g ∘ f ⁻¹' s = f ⁻¹' g ⁻¹' s
--
-- image
--
-- mem_image                     (f : α → β) (s : Set α) (y : β) : y ∈ f '' s ↔ ∃ x ∈ s, f x = y
-- mem_image_of_mem              (f : α → β) (h : x ∈ a) : f x ∈ f '' a
-- image_mono                    (h : s ⊆ t) : f '' s ⊆ f '' t
-- image_union                   (f : α → β) (s t : Set α) : f '' (s ∪ t) = f '' s ∪ f '' t
-- image_comp                    (f : β → γ) (g : α → β) (a : Set α) : f ∘ g '' a = f '' g '' a
--
-- image_preimage
--
-- image_subset_iff             : f '' s ⊆ t ↔ s ⊆ f ⁻¹' t
-- subset_preimage_image        (f : α → β) (s : Set α) : s ⊆ f ⁻¹' f '' s
-- image_preimage_subset        (f : α → β) (s : Set β) : f '' f ⁻¹' s ⊆ s
-- preimage_image_eq            (s : Set α) (h : Injective f) : f ⁻¹' f '' s = s
-- image_preimage_eq            (s : Set β) (h : Surjective f) : f '' f ⁻¹' s = s
--
-- intersection
--
-- image_inter_subset           (f : α → β) (s t : Set α) : f '' (s ∩ t) ⊆ f '' s ∩ f '' t
-- image_inter                  (H : Injective f) : f '' (s ∩ t) = f '' s ∩ f '' t
-- image_sdiff                  (H : Injective f) : f '' (s \ t) = f '' s \ f '' t
-- image_inter_preimage         (f : α → β) (s : Set α) (t : Set β) : f '' (s ∩ f ⁻¹' t) = f '' s ∩ t
--
-- range restrictions
-- mem_range                    : x ∈ range f ↔ ∃ y, f y = x
-- range_eq_univ                : range f = univ ↔ Surjective f
-- range_comp                   (g : α → β) (f : ι → α) : range (g ∘ f) = g '' range f
-- Set.InjOn                    InjOn (f : α → β) (s : Set α) : Prop
--
-- function families
--
-- preimage_iUnion              f ⁻¹' ⋃ i, s i = ⋃ i, f ⁻¹' s i
-- прообраз объединения семейства множеств при f равен объединению семейства прообразов каждого из множеств семейства при f
--
-- preimage_iInter              f ⁻¹' ⋂ i, s i = ⋂ i, f ⁻¹' s i
-- прообраз пересечения семейства множеств при f равен пересечению прообразов при f множеств этого семейства
--
-- образ f объединения семейства множеств равен объединению семейства образов f множеств этого семейства
-- image_iUnion                 f '' (⋃ i, A i) = ⋃ i, f '' A i
--
-- образ пересечения семейства множеств по индексам i включен в семейство образов f множеств по индексам i
-- image_iInter_subset          f '' (⋂ i, A i) ⊆ i, f '' A i
--
-- inverses
-- RightInverse                 (g : β → α) (f : α → β) : Prop
-- LeftInverse.injective        : LeftInverse g f → Injective f
-- RightInverse.surjective      (h : RightInverse g f) : Surjective f
-- LeftInverse.comp_eq_id       : f ∘ g = id
--
-- choice
--
-- Classical.choose             (h : ∃ x, p x) : α
-- Classical.choose_spec        (h : ∃ x, p x) : p (Classical.choose h)
--
--
-- prime_divisibility
-- #reduce Nat.Prime.dvd_mul
Information
Nat.Prime.dvd_mul
Line 43
#reduce Nat.Prime.dvd_of_dvd_pow
Information
Nat.Prime.dvd_of_dvd_pow
Line 46
#reduce Nat.dvd_gcd
Information
Nat.dvd_gcd
Line 49
#reduce Nat.Coprime
Information
fun m n => m.gcd n = 1
Line 52
#check' mul_right_inj'
Information
mul_right_inj' (ha : a ≠ 0) : a * b = a * c ↔ b = c
/-

invFun (f : α → β) : β → α

invFun_eq (h : ∃ a, f a = b) : f (invFun f b) = b

leftInverse_invFun (hf : Injective f) : LeftInverse (invFun f) f

Embedding.schroeder_bernstein (hf : Injective f) (hg : Injective g) : ∃ h, Bijective h
-/
---
----
-----
--
-- hf : True → a = a'
-- simp only [forall_const] at hf
-- hf : a = a'
--
--eq_iff_iff                    : a = b ↔ (a ↔ b)
--iff_true                      (p : Prop) : (p ↔ True) = p

--- если остается только True, доказывает это simp only

--
-- Set.iInter_of_empty iInter_of_empty (s : ι → Set α) : ⋂ i, s i = univ

-- Из равенства множеств получить эквивалентность
-- принадлежности произвольного элемента.

--rw [Set.ext_iff] at h
