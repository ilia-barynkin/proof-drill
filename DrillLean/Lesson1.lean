-- 1
-- Дано: из P следует Q, из Q следует R.
-- Нужно доказать: из P следует R.
-- Можно использовать: intro, применение гипотез как функций, exact, apply.

example (P Q R : Prop)
    (hpq : P → Q)
    (hqr : Q → R) :
    P → R := by
  intro hp
  exact hqr (hpq hp)


--2

-- Дано: пара, внутри которой лежат P ∧ Q и R.
-- Нужно собрать P ∧ (Q ∧ R).
-- Можно использовать: intro, constructor, .1, .2, .left, .right.

example (P Q R : Prop) :
    (P ∧ Q) ∧ R → P ∧ (Q ∧ R) := by
  intro hpqr
  constructor
  · exact hpqr.1.1
  · constructor
    · exact hpqr.1.2
    · exact hpqr.2


--3
-- Дано: P эквивалентно Q.
-- Нужно построить направление от Q к P.
-- Можно использовать: intro, .1, .2, применение импликации, exact.

example (P Q : Prop)
    (h : P ↔ Q) :
    Q → P := by
  intro hq
  exact h.2 hq



--4
-- Дано: и из P, и из Q можно получить R.
-- Нужно доказать R, если известно только P ∨ Q.
-- Можно использовать: intro, cases, exact, применение гипотез.

example (P Q R : Prop)
    (hp : P → R)
    (hq : Q → R) :
    P ∨ Q → R := by
  intro hpqr
  cases hpqr with
  | inl hpqr_l =>
    exact hp hpqr_l
  | inr hpqr_r =>
    exact hq hpqr_r


--5
-- Дано: существует некоторый объект x, для которого одновременно верны P x и Q x.
-- Нужно доказать: существует объект, для которого верно Q.
-- Можно использовать: cases, .1/.2, Exists.intro, exact.

example (A : Type)
    (P Q : A → Prop)
    (h : ∃ x : A, P x ∧ Q x) :
    ∃ x : A, Q x := by
  cases h with
  | intro x hpqa =>
    apply Exists.intro x
    exact hpqa.2


--6
-- Дано: P выполняется для любого объекта A.
-- Нужно доказать: для любого объекта одновременно верны P x и ещё раз P x.
-- Можно использовать: intro, применение h к конкретному объекту, constructor, exact.

example (A : Type)
    (P : A → Prop)
    (h : ∀ x : A, P x) :
    ∀ x : A, P x ∧ P x := by
    intro x
    constructor
    · exact h x
    · exact h x


--7
-- Дано: a = b и b = c.
-- Нужно получить равенство в обратную сторону: c = a.
-- Можно использовать: rw, .symm, exact

example (A : Type)
    (a b c : A)
    (hab : a = b)
    (hbc : b = c) :
    c = a := by
  rw [←hab] at hbc
  rw [←hbc]
