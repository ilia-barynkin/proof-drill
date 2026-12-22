import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.C05_NumberTheory.Lesson078

#check' Nat.succ_ne_zero
#check' Nat.succ.inj
#check' Nat.rec

inductive U where
  | zero : U
  | succ : U → U
namespace U
@[simp] def add : U → U → U
  | x, zero => x
  | x, succ y => succ (add x y)
@[simp] def mul : U → U → U
  | _, zero => zero
  | x, succ y => add (mul x y) x
@[simp] theorem zero_add (n : U) : zero.add n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [add, ih]
@[simp] theorem add_zero (n : U) : n.add zero = n := by
  induction n
  rw [add]
  rfl
@[simp] theorem succ_add (m n : U) : add m.succ n = succ (add m n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [add, ih]
@[simp] theorem add_succ (m n : U) : add m n.succ = succ (m.add n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [add]
@[simp] theorem add_comm (m n : U) : add m n = add n m := by
  induction n with
  | zero => exact (zero_add m).symm
  | succ n ih => simp [add, succ_add, ih]
end U

@[simp] theorem own_add_right_comm (a b c : U) :
    (a.add b).add c = (a.add c).add b := by
  induction' a
  induction' b
  induction' c
  simp
  simp
  simp
  simp_all

@[simp] theorem own_add_assoc
  (a b c : U) :
  U.add (U.add a b) c = U.add a (U.add b c) := by
  induction' a
  induction' b
  induction' c
  simp
  simp
  simp
  simp_all

@[simp] theorem own_zero_mul
  (n : U) :
  U.mul U.zero n = U.zero := by
  induction' n
  simp
  simp_all

@[simp] theorem own_mul_zero
  (n : U) :
  U.mul n U.zero = U.zero := by
  induction' n
  simp
  simp_all

@[simp] theorem own_zero_succ_mul_right
  (n : U) :
  U.mul U.zero.succ n = n  := by
  induction' n
  simp
  simp_all

@[simp] theorem own_zero_succ_mul_left
  (n : U) :
  U.mul n U.zero.succ = n  := by
  induction' n
  simp
  simp_all

@[simp] theorem own_zero_succ_mul
  (n : U) :
  U.mul U.zero n.succ = U.zero := by
  simp

@[simp] theorem own_zero_mul_succ
  (n : U) :
  U.mul n.succ U.zero = U.zero := by
  simp

@[simp] theorem symm
  (n m : U) :
  n = m <-> m = n := by
  constructor
  intro h
  rw [h]
  intro h
  rw [h]

@[simp] theorem own_mul_succ (a b : U) :
    a.mul b.succ = (a.mul b).add a := by
  simp

@[simp] theorem own_succ_mul (a b : U) :
  a.succ.mul b = b.add (a.mul b) := by
  induction' b
  simp_all
  rename_i b h
  simp
  rw [h, <-own_add_assoc]
  simp


@[simp] theorem own_succ_mul_left (a b : U) :
    a.succ.mul b = (a.mul b).add b := by
  simp_all


@[simp] theorem own_mul_comm
  (a b : U) :
  U.mul a b = U.mul b a := by
  induction' a
  induction' b
  simp
  simp
  simp_all


@[simp] theorem own_mul_add
  (a b c : U) :
  U.mul a (U.add b c) = U.add (U.mul a b) (U.mul a c) := by
  induction' a
  induction' b
  induction' c
  simp
  simp
  simp
  rename_i a ih
  rw [own_succ_mul, own_succ_mul, own_succ_mul]
  set _0 := a.mul c
  set _1 := a.mul b
  rw [own_add_assoc, own_add_assoc]
  rw [ih]
  conv =>
  pattern _1.add (c.add _0)
  rw [<-own_add_assoc]
  simp


end DrillLean.C05_NumberTheory.Lesson078
