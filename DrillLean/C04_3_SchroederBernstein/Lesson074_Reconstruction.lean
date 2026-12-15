import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.C04_3_SchroederBernstein.Lesson074

noncomputable section
open Classical

-- Слой с номером 0 исключает весь образ g; следующий строится двумя образами.
def layer {α β : Type*} (f : α → β) (g : β → α) : ℕ → Set α
  | 0 => univ \ g '' univ
  | n + 1 => g '' (f '' layer f g n)

-- region объединяет семейство слоёв в одно множество элементов α.
def region {α β : Type*} (f : α → β) (g : β → α) : Set α := ⋃ n, layer f g n

-- Обе ветви if имеют тип β; выбранная обратная использует Nonempty β.
def candidate {α β : Type*} [Nonempty β] (f : α → β) (g : β → α) (x : α) : β :=
  if x ∈ region f g then f x else invFun g x

theorem mem_reg
  {α β : Type*}
  (f : α → β)
  (g : β → α)
  (x : α)
  (hx: x ∈ region f g) : ∃ i, x ∈ layer f g i := by
  unfold region at hx
  simp only [mem_iUnion] at hx
  exact hx

theorem not_mem_reg
  {α β : Type*}
  (f : α → β)
  (g : β → α)
  (x : α)
  (hx: x ∉ region f g) : ∀ (i : ℕ), x ∉ layer f g i := by
  unfold region at hx
  simp only [mem_iUnion] at hx
  simp only [not_exists] at hx
  change ∀ (i : ℕ), x ∉ layer f g i at hx
  exact hx


theorem outside_right_inverse
  {α β: Type*}
  [Nonempty β]
  (f : α -> β)
  (g : β -> α)
  {x : α}
  (hx : x ∉ region f g) :
  g (invFun g x) = x := by
  apply invFun_eq
  unfold region at hx
  unfold layer at hx
  simp only [mem_iUnion] at hx
  simp only [not_exists] at hx
  specialize hx 0
  simp at hx
  exact hx

theorem on_ith_layer
  {α β : Type*}
  (f : α → β)
  (g : β → α)
  {x : α}
  (i : ℕ)
  (h : x ∉ layer f g i) :
  (match i with
    | 0     => ∃ y : β, x = g y
    | n + 1 => ∀ y : β, y ∈ f '' layer f g n → x ≠ g y) := by
    unfold layer
    cases i with
    | zero =>
      simp_all
      unfold layer at h
      simp only [image_univ, Set.mem_sdiff, mem_range, mem_univ, true_and, not_exists] at h
      by_contra!
      simp_all
      obtain ⟨y, h⟩ := h
      specialize this y
      absurd this
      exact h.symm

    | succ n =>
      simp_all
      change x ∉ g '' (f '' layer f g n) at h
      intro x'
      unfold layer at h
      by_contra! hc
      simp_all
      obtain ⟨hc1, hc2⟩ := hc

      specialize h x'
      specialize h hc1
      simp at h


theorem mem_not_mem_reg
  {α β : Type*}
  [Nonempty β]
  (f : α → β)
  (g : β → α)
  {a1 a2 : α}
  (ha1 : a1 ∈ region f g)
  (ha2 : a2 ∉ region f g)
  (hcn : f a1 = invFun g a2 )
  : a1 = a2 := by
  have ha2' := not_mem_reg f g a2 ha2
  have ha1' := mem_reg f g a1 ha1
  obtain ⟨i, ha1⟩ := ha1'
  --have ha2 (i + 1)
  have ha2'' := ha2' (i + 1)
  have ha2_succ := on_ith_layer f g (i + 1) ha2''
  simp at ha2_succ
  specialize @ha2_succ a1 ha1
  replace hcn := congrArg g hcn
  have hg := outside_right_inverse f g ha2
  rw [hg] at hcn
  rw [hcn] at ha2_succ
  contradiction

theorem candidate_injective
  {α β : Type*}
  [Nonempty β]
  (f : α → β)
  (g : β → α)
  (hf : Injective f) :
  Injective (candidate f g) := by
  rintro a1 a2 hcn
  unfold candidate at hcn
  --h✝¹ : a1 ∈ region f g ∨ h✝ : a1 ∉ region f g
  split at hcn
  --h✝¹ : a2 ∈ region f g ∨ h✝ : a2 ∉ region f g
  split at hcn
  -- a1 ∈ region f g ∧ a2 ∈ region f g
  exact hf hcn

  rename_i ha_1 ha_2
  exact mem_not_mem_reg f g ha_1 ha_2 hcn
  split at hcn
  rename_i ha_1 ha_2

  exact (mem_not_mem_reg f g ha_2 ha_1 (hcn.symm)).symm
  rename_i ha_1 ha_2
  rename_i inst
  have hori_1 := @outside_right_inverse α β inst f g a1 ha_1
  have hori_2 := @outside_right_inverse α β inst f g a2 ha_2
  simp_all only


theorem candidate_surjective
  {α β : Type*}
  [Nonempty β]
  (f : α → β)
  (g : β → α)
  (hg : Injective g)
  : Surjective (candidate f g) := by
  intro y
  by_cases hy : g y ∈ region f g
  · replace hy := mem_reg f g (g y) hy
    rcases hy with ⟨i, h⟩
    rcases i with _ | i
    · simp [layer] at h
    simp [layer] at h
    rcases h with ⟨w, hw, h⟩
    use w
    simp [candidate]
    have hwr : w ∈ region f g := by
      simp [region]
      use i
    simp [hwr]
    apply hg
    exact h
  have holi := leftInverse_invFun hg
  use (g y)
  simp [candidate]
  simp [hy]
  apply holi

theorem bernstein_reconstructed
  {α β : Type*}
  {f : α → β}
  {g : β → α}
  (hf : Injective f)
  (hg : Injective g)
  : ∃ h : α → β, Bijective h := by
  have hnee := isEmpty_or_nonempty β
  cases hnee
  swap
  · rename_i inst
    have hsurj := candidate_surjective f g hg
    have hsinj := candidate_injective f g hf
    apply Exists.intro (candidate f g)
    simp [Bijective, hsurj, hsinj]
  · rename_i ninst
    unfold Bijective
    by_contra!
    specialize this f hf
    apply this
    intro b
    exfalso
    apply ninst.false b


end

end DrillLean.C04_3_SchroederBernstein.Lesson074
