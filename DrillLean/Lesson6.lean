import Mathlib


/- ============================================================
   Задача 1. Нижняя граница функции
   ============================================================

Дано:
  функция f;
  конкретная точка x;
  известно, что f x ≥ a.

Нужно доказать:
  существует такое значение y, что y ≥ a.

Смысл:
  witness здесь можно взять прямо из уже имеющихся данных.

Можно использовать:
  apply Exists.intro (f x)
  exact Exists.intro (f x) hx

  exact
  apply
  Exists.intro
-/

example
    (f : ℝ → ℝ)
    (x a : ℝ)
    (hx : f x ≥ a) :
    ∃ y : ℝ, y ≥ a := by
  apply Exists.intro (f x)
  exact hx



/- ============================================================
   Задача 2. Упрощённое ε-δ условие
   ============================================================

Дано:
  существует δ > 0 такое, что все x достаточно близкие к a
  дают f x достаточно близкое к L.

Нужно доказать:
  существует положительное число.

Здесь witness уже находится внутри h.

Можно использовать:
  cases h with
  | intro δ hδ => ...

  hδ.1
  hδ.2

  apply Exists.intro δ
  exact Exists.intro δ hδ.1

  cases
  exact
  apply
  .1
  .2
-/

example
    (f : ℝ → ℝ)
    (a L ε : ℝ)
    (h :
      ∃ δ : ℝ,
        δ > 0 ∧
        ∀ x : ℝ,
          |x - a| < δ →
          |f x - L| < ε) :
    ∃ r : ℝ, r > 0 := by
  cases h with
  |intro r h =>
  apply Exists.intro r
  simp
  cases h with
  |intro lhs rhs => exact lhs




/- ============================================================
   Задача 3. Монотонная функция
   ============================================================

Дано:
  f монотонна;
  x ≤ y.

Нужно доказать:
  существует z между f x и некоторой верхней границей,
  причём в качестве z можно выбрать уже знакомое значение.

Формально нужно:
  ∃ z, f x ≤ z

Можно использовать:
  hmono x y hxy

  apply Exists.intro (f y)
  exact Exists.intro (f y) (hmono x y hxy)

  apply
  exact
  Exists.intro
-/

example
    (f : ℝ → ℝ)
    (x y : ℝ)
    (hmono :
      ∀ a b : ℝ,
        a ≤ b →
        f a ≤ f b)
    (hxy : x ≤ y) :
    ∃ z : ℝ, f x ≤ z := by
  apply Exists.intro (f x)
  trivial -- по-моему ты тут объебался потребовав ≤ z вместо < z


/- ============================================================
   Задача 4. Граф и промежуточная вершина
   ============================================================

Дано:
  Edge a b означает наличие ребра a → b;

  существует вершина mid такая, что
    src → mid
  и
    mid → dst;

  отношение Edge транзитивно.

Нужно доказать:
  существует вершина v такая, что
    src → v
  и
    v → dst.

Обрати внимание:
  здесь НЕ нужно придумывать новый witness.
  Подходящий уже лежит внутри hPath.

Можно использовать:
  cases hPath with
  | intro mid hmid => ...

  hmid.1
  hmid.2

  apply Exists.intro mid
  exact Exists.intro mid hmid

  constructor
  exact

  cases
  .1
  .2
  Exists.intro
-/

example
    (Edge : ℕ → ℕ → Prop)
    (src dst : ℕ)
    (hPath :
      ∃ mid : ℕ,
        Edge src mid ∧
        Edge mid dst)
    (hTrans :
      ∀ a b c : ℕ,
        Edge a b →
        Edge b c →
        Edge a c) :
    ∃ v : ℕ,
      Edge src v ∧ Edge v dst := by
      exact hPath



/- ============================================================
   Задача 5. Eventually: перенос свойства
   ============================================================

def Eventually
    (u : ℕ → ℝ)
    (P : ℝ → Prop) : Prop :=
  ∃ N : ℕ,
    ∀ n : ℕ,
      n ≥ N →
      P (u n)


Дано:
  начиная с некоторого N выполняется P (u n);

  для любого x:
    P x → Q x.

Нужно доказать:
  начиная с некоторого момента выполняется Q (u n).

Напоминание:
  после unfold Eventually цель содержит ∃ N.

  А запись

    ∀ n, n ≥ N → ...

  разбирается через intro n / intro hn.

Можно использовать:
  unfold Eventually at h
  unfold Eventually

  cases h with
  | intro N hN => ...

  apply Exists.intro N

  intro n
  intro hn

  hN n hn
  hPQ (u n) (hN n hn)

  exact hPQ (u n) (hN n hn)

  cases
  intro
  apply
  exact
  Exists.intro
-/

def Eventually
    (u : ℕ → ℝ)
    (P : ℝ → Prop) : Prop :=
  ∃ N : ℕ,
    ∀ n : ℕ,
      n ≥ N →
      P (u n)

example
    (u : ℕ → ℝ)
    (P Q : ℝ → Prop)
    (h : Eventually u P)
    (hPQ :
      ∀ x : ℝ,
        P x →
        Q x) :
    Eventually u Q := by
    unfold Eventually at *
    cases h with
    | intro r h =>
      apply Exists.intro r
      intro n g
      exact hPQ (u n) (h n g)



/- ============================================================
   Задача 6. Инвариант алгоритма
   ============================================================

Дано:
  Step s s' — допустимый шаг алгоритма;
  Inv s — инвариант;

  из состояния s существует следующий шаг;

  каждый шаг из состояния с Inv
  приводит в состояние, где Inv тоже выполняется.

Нужно доказать:
  существует следующее состояние s',
  причём:
    Step s s'
  и
    Inv s'.

Главный вопрос:
  откуда взять witness s'?

Можно использовать:
  cases hNext with
  | intro s' hStep => ...

  apply Exists.intro s'

  constructor

  exact hStep
  exact hPres s s' hInv hStep

  cases
  constructor
  apply
  exact
  Exists.intro
  .1
  .2
-/

example
    (State : Type)
    (Step : State → State → Prop)
    (Inv : State → Prop)
    (s : State)
    (hInv : Inv s)
    (hNext :
      ∃ s' : State,
        Step s s')
    (hPres :
      ∀ a b : State,
        Inv a →
        Step a b →
        Inv b) :
    ∃ s' : State,
      Step s s' ∧
      Inv s' := by
  cases hNext with
  | intro s' h =>
  have hInv' := hPres s s' hInv h
  apply Exists.intro s'
  constructor
  · exact h
  · exact hInv'


/- ============================================================
   Задача 7. Два последовательных шага графа
   ============================================================

Дано:
  из a существует ребро в некоторую вершину b;

  для любой такой b,
  если Edge a b,
  то существует c с Edge b c.

Нужно доказать:
  существуют b и c такие, что

    Edge a b ∧ Edge b c

Здесь два вложенных ∃.

Очень важно следить за scope:
  b доступна только после распаковки первого ∃;
  c доступна только после распаковки второго ∃.

Можно использовать:
  cases hFirst with
  | intro b hab => ...

  hNext b hab

  cases hNext b hab with
  | intro c hbc => ...

  apply Exists.intro b
  apply Exists.intro c

  exact Exists.intro b (...)
  exact Exists.intro c (...)

  constructor
  exact hab
  exact hbc

  cases
  constructor
  apply
  exact
  Exists.intro
-/

example
    (Edge : ℕ → ℕ → Prop)
    (a : ℕ)
    (hFirst :
      ∃ b : ℕ,
        Edge a b)
    (hNext :
      ∀ b : ℕ,
        Edge a b →
        ∃ c : ℕ,
          Edge b c) :
    ∃ b : ℕ,
      ∃ c : ℕ,
        Edge a b ∧
        Edge b c := by
        cases hFirst with
        | intro b h =>
        have h' := hNext b h
        cases h' with
        | intro c h'' =>
        apply Exists.intro b
        apply Exists.intro c
        constructor
        · exact h
        · exact h''
