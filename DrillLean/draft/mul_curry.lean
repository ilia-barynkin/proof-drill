import Mathlib

set_option autoImplicit false
open Function
open Classical

def mul_fn_1 (a : ℕ) (b : ℕ := 1) : ℕ := a * b

example
:
  Injective mul_fn_1 := by
  intro a1 a2 h
  simp at h
  by_contra! h'
  simp at h'
  change a1 * 1 = a2 * 1 at h
  simp at h
  contradiction

example
:
  Surjective mul_fn_1 := by
  intro b
  apply Exists.intro b
  dsimp
  change b * 1 = b
  ring

def mul_fn (a : ℕ) (b : ℕ) : ℕ := a * b

theorem inj_uncurry :
  Injective mul_fn := by
  intro a b h
  have hcg : ∀ w :ℕ, mul_fn a w = mul_fn b w := by
    intro w
    have := congrFun h w
    exact this

  specialize hcg 1
  change a * 1 = b * 1 at hcg
  rw [mul_one, mul_one] at hcg
  exact hcg

theorem srj_curry :
  ¬ Surjective mul_fn := by
  sorry
