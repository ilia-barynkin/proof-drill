-- 1
--
-- Дано:
-- для любого x из A, если P x, то Q x;
-- также известно, что P выполняется для любого x.
--
-- Нужно доказать:
-- Q выполняется для любого x.
--
-- Можно использовать: intro, применение гипотез как функций, exact, apply.

example (A : Type)
    (P Q : A → Prop)
    (hpq : ∀ x : A, P x → Q x)
    (hp : ∀ x : A, P x) :
    ∀ x : A, Q x := by
    intro x
    exact (hpq x) (hp x) -- я тут сто лет пытался объяснить этому говну в каком порядке это надо применить


-- 2
--
-- Дано:
-- существует x, для которого одновременно верны P x и Q x.
--
-- Нужно доказать:
-- существует x, для которого верно Q x ∧ P x.
--
-- Можно использовать: cases, Exists.intro, constructor, .1, .2, exact.

example (A : Type)
    (P Q : A → Prop)
    (h : ∃ x : A, P x ∧ Q x) :
    ∃ x : A, Q x ∧ P x := by
    cases h with
    | intro x hx =>
    exact Exists.intro x hx.symm -- я даже не знаю как прочитать это доказательство по-человечески


-- 3
--
-- Дано:
-- P эквивалентно Q;
-- из Q следует R.
--
-- Нужно доказать:
-- из P следует R.
--
-- Можно использовать: intro, .1, .2, exact, apply, применение гипотез.

example (P Q R : Prop)
    (hpq : P ↔ Q)
    (hqr : Q → R) :
    P → R := by
    intro a
    have h := hpq.1 a
    exact hqr h


-- 4
--
-- Дано:
-- известно P ∨ Q;
-- из P можно получить R ∧ S;
-- из Q можно получить R ∧ S.
--
-- Нужно доказать:
-- R.
--
-- Можно использовать: cases, .1, .left, exact, применение гипотез.

example (P Q R S : Prop)
    (h : P ∨ Q)
    (hp : P → R ∧ S)
    (hq : Q → R ∧ S) :
    R := by
  cases h with
  | inl h =>
  exact (hp h).1
  | inr h =>
  exact (hq h).1

-- 5
--
-- Дано:
-- для любого x верно P x ↔ Q x;
-- существует x, для которого верно P x.
--
-- Нужно доказать:
-- существует x, для которого верно Q x.
--
-- Можно использовать: cases, Exists.intro, .1, .2, exact, применение гипотез.

example (A : Type)
    (P Q : A → Prop)
    (hiff : ∀ x : A, P x ↔ Q x)
    (hex : ∃ x : A, P x) :
    ∃ x : A, Q x := by
    cases hex with
    | intro x h =>
    have hiff_rv := (hiff x).1
    have _2 := hiff_rv h
    exact Exists.intro x _2


-- 6
--
-- Дано:
-- a = b;
-- P a;
-- Q b.
--
-- Нужно доказать:
-- существует x, для которого одновременно верны P x и Q x.
--
-- Можно использовать: rw, Exists.intro, constructor, exact, .symm.

example (A : Type)
    (P Q : A → Prop)
    (a b : A)
    (hab : a = b)
    (hPa : P a)
    (hQb : Q b) :
    ∃ x : A, P x ∧ Q x := by
    apply Exists.intro a
    constructor
    · exact hPa
    · rw [hab] at *
      exact hQb

-- 7
--
-- Дано:
-- если P, то Q;
-- Q невозможно.
--
-- Нужно доказать:
-- P невозможно.
--
-- Напоминание: ¬P — это P → False.
--
-- Можно использовать: intro, exact, apply, применение гипотез как функций.

example (P Q : Prop)
    (hpq : P → Q)
    (hnq : ¬ Q) :
    ¬ P := by
    intro p
    have q:= hpq p
    exact hnq q


-- 8
--
-- Дано:
-- существует x, для которого верно P x ∨ Q x;
-- из любого P x следует R;
-- из любого Q x тоже следует R.
--
-- Нужно доказать:
-- R.
--
-- Можно использовать: cases, exact, apply, применение гипотез.

example (A : Type)
    (P Q : A → Prop)
    (R : Prop)
    (hex : ∃ x : A, P x ∨ Q x)
    (hp : ∀ x : A, P x → R)
    (hq : ∀ x : A, Q x → R) :
    R := by
    cases hex with
    | intro a h =>
      cases h with
      | inl hlhs =>
        exact hp a hlhs
      | inr hrhs =>
        exact hq a hrhs
