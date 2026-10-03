import Mathlib


-- 1. Двухшаговый путь в графе
--
-- TwoStep Edge a c означает:
-- существует промежуточная вершина b,
-- такая что есть ребро a -> b и ребро b -> c.
--
-- Дано:
-- граф симметричный: любое ребро можно развернуть;
-- существует двухшаговый путь a -> b -> c.
--
-- Нужно доказать:
-- существует двухшаговый путь c -> b -> a.
--
-- Можно использовать:
-- cases, Exists.intro, constructor, .1, .2,
-- применение symmetric к вершинам и доказательству ребра.

def TwoStep {V : Type} (Edge : V → V → Prop) (a c : V) : Prop :=
  ∃ b : V, Edge a b ∧ Edge b c

example {V : Type}
    (Edge : V → V → Prop)
    (symmetric : ∀ x y, Edge x y → Edge y x)
    (a c : V)
    (h : TwoStep Edge a c) :
    TwoStep Edge c a := by
    unfold TwoStep at *
    cases h with
    | intro b h =>
      apply Exists.intro b
      constructor
      · exact symmetric b c (h.right)
      · exact symmetric a b (h.1)


-- 2. Промежуточная вершина
--
-- Дано:
-- известно, что существует двухшаговый путь a -> ? -> c.
--
-- Нужно доказать:
-- существует конкретная вершина m,
-- из которой есть ребро в c.
--
-- Здесь смысл ∃ очень буквальный:
-- надо достать промежуточную вершину из TwoStep
-- и предъявить её как искомую.
--
-- Можно использовать:
-- unfold TwoStep, cases, Exists.intro, .1, .2.

example {V : Type}
    (Edge : V → V → Prop)
    (a c : V)
    (h : TwoStep Edge a c) :
    ∃ m : V, Edge m c := by
    unfold TwoStep at *
    cases h with
    | intro m h
    apply Exists.intro m
    exact h.2


-- 3. Существование корня функции
--
-- HasRoot f означает:
-- существует x, для которого f x = 0.
--
-- Дано:
-- f и g совпадают в каждой точке;
-- у f существует корень.
--
-- Нужно доказать:
-- у g тоже существует корень.
--
-- Смысл:
-- из гипотезы о корне надо извлечь конкретный x,
-- а затем доказать, что тот же x подходит для g.
--
-- Можно использовать:
-- cases, Exists.intro, rw, exact,
-- применение hfg к конкретному x.

def HasRoot (f : ℝ → ℝ) : Prop :=
  ∃ x : ℝ, f x = 0

example (f g : ℝ → ℝ)
    (hfg : ∀ x, f x = g x)
    (hf : HasRoot f) :
    HasRoot g := by
    --unfold HasRoot at *
    cases hf with
    | intro x h
    have hgf := hfg x
    rw [hgf] at h
    apply Exists.intro x
    exact h


-- 4. Почти ε-δ структура
--
-- HasDelta P означает:
-- для каждого положительного ε
-- можно подобрать положительное δ,
-- для которого выполняется P ε δ.
--
-- Дано:
-- для P подходящее δ всегда существует;
-- любой δ, который подходит для P,
-- автоматически подходит и для Q.
--
-- Нужно доказать:
-- для Q тоже всегда можно подобрать δ.
--
-- Здесь δ — именно конкретный свидетель существования,
-- а не абстрактное "что-то существует".
--
-- Можно использовать:
-- intro, cases, Exists.intro, constructor,
-- .1, .2, exact, применение hPQ.

def HasDelta (P : ℝ → ℝ → Prop) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ P ε δ

example (P Q : ℝ → ℝ → Prop)
    (hP : HasDelta P)
    (hPQ : ∀ ε δ, P ε δ → Q ε δ) :
    HasDelta Q := by
    unfold HasDelta at *
    intro ε a
    have s := hP ε a -- ебать как я ненавижу лин
    cases s with
    | intro δ h =>
      apply Exists.intro δ
      constructor
      · have some := h.left
        exact some
      · have r := h.right
        have rr := hPQ ε δ r
        exact rr




-- 5. Транзитивность достижимости
--
-- Reachable — произвольное отношение "из x можно попасть в y".
--
-- Дано:
-- Reachable транзитивно;
-- существует промежуточная вершина m:
-- a достижима до m, а m достижима до b.
--
-- Нужно доказать:
-- b достижима из a.
--
-- Здесь ∃ используется не в цели, а в гипотезе:
-- промежуточную вершину надо сначала извлечь.
--
-- Можно использовать:
-- cases, .1, .2, exact,
-- применение trans к a, m, b.

example {V : Type}
    (Reachable : V → V → Prop)
    (trans : ∀ a b c, Reachable a b → Reachable b c → Reachable a c)
    (a b : V)
    (h : ∃ m : V, Reachable a m ∧ Reachable m b) :
    Reachable a b := by
  cases h with
  | intro w h =>
    have s := trans a w b
    exact s h.left h.right


-- 6. Существование решения уравнения после замены правой части
--
-- Дано:
-- существует x, для которого f x = y;
-- известно y = z.
--
-- Нужно доказать:
-- существует x, для которого f x = z.
--
-- Здесь надо сохранить тот же найденный x,
-- а изменить только свойство, которое про него доказывается.
--
-- Можно использовать:
-- cases, Exists.intro, rw, exact, .symm.

example {A : Type}
    (f : A → ℝ)
    (y z : ℝ)
    (hyz : y = z)
    (h : ∃ x : A, f x = y) :
    ∃ x : A, f x = z := by
  cases h with
  | intro x h
  rw [hyz] at h
  exact Exists.intro x h


-- 7. Два существования с одним и тем же объектом
--
-- Дано:
-- существует x, для которого одновременно A x и B x.
--
-- Нужно доказать сразу две вещи:
-- существует объект с A,
-- и существует объект с B.
--
-- Обрати внимание:
-- из исходного ∃ можно взять ОДИН конкретный x
-- и использовать его для построения обоих новых ∃.
--
-- Можно использовать:
-- cases, constructor, Exists.intro, .1, .2, exact.

example {X : Type}
    (A B : X → Prop)
    (h : ∃ x : X, A x ∧ B x) :
    (∃ x : X, A x) ∧ (∃ x : X, B x) := by
  constructor
  · cases h with
    | intro x h
    apply Exists.intro x
    exact h.left
  · cases h with
    | intro x h
    apply Exists.intro x
    exact h.right
