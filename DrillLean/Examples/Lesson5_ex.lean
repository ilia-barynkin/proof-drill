-- Цель ∃: выбираем конкретный объект
example (A : Type) (P : A → Prop)
    (a : A) (ha : P a) :
    ∃ x, P x := by
  apply Exists.intro a
  exact ha


-- То же самое сразу готовым термом
example (A : Type) (P : A → Prop)
    (a : A) (ha : P a) :
    ∃ x, P x := by
  exact Exists.intro a ha


-- Гипотеза ∃: достаём конкретный объект и доказательство свойства
example (A : Type) (P : A → Prop)
    (h : ∃ x, P x) :
    ∃ y, P y := by
  cases h with
  | intro x hx =>
      -- здесь x : A
      --       hx : P x
      exact Exists.intro x hx


-- ∃ вместе с ∧
example (A : Type) (P Q : A → Prop)
    (h : ∃ x, P x ∧ Q x) :
    ∃ x, Q x := by
  cases h with
  | intro x hx =>
      -- hx.1 : P x
      -- hx.2 : Q x
      exact Exists.intro x hx.2


-- ∀: вводим произвольный объект
example (A : Type) (P : A → Prop)
    (h : ∀ x, P x) :
    ∀ y, P y := by
  intro y
  exact h y


-- ∀ + ∃:
-- сначала вводим произвольный ε,
-- а потом уже выбираем δ для этого ε
example (A B : Type)
    (Good : A → B → Prop)
    (h : ∀ a, ∃ b, Good a b) :
    ∀ a, ∃ b, Good a b := by
  intro a
  exact h a


-- Переписывание равенства
example (A : Type) (f : A → ℝ)
    (x : A) (a b : ℝ)
    (hfx : f x = a)
    (hab : a = b) :
    f x = b := by
  rw [hfx]
  exact hab
