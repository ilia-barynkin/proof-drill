import Mathlib


-- 1. "Начиная с некоторого номера"
--
-- Eventually u P означает:
-- существует номер N такой, что для всех n ≥ N
-- выполняется свойство P (u n).
--
-- Дано:
-- начиная с некоторого номера элементы u удовлетворяют P;
-- любой элемент, удовлетворяющий P, также удовлетворяет Q.
--
-- Нужно доказать:
-- начиная с некоторого номера элементы u удовлетворяют Q.
--
-- Здесь ∃ означает конкретный номер N.
--
-- Можно использовать:
-- unfold, cases, Exists.intro, intro, exact,
-- применение hPQ.

def Eventually
    (u : ℕ → ℝ)
    (P : ℝ → Prop) : Prop :=
  ∃ N : ℕ,
    ∀ n : ℕ,
      n ≥ N →
      P (u n)

-- ЭТО ПИЗДЕЦ, ТЫ БЛЯТЬ МЕНЯ ВЫЕБАЛ В МОЗГ ЭТОЙ ХУЙНЕЙ
example
    (u : ℕ → ℝ)
    (P Q : ℝ → Prop)
    (h : Eventually u P)
    (hPQ : ∀ x : ℝ, P x → Q x) :
    Eventually u Q := by
    unfold Eventually at *
    cases h with
    | intro N h =>
      apply Exists.intro N
      intro n hn
      have s:= hPQ (u n) -- 0) идите все нахуй
      have l := h n hn -- 1) впизду
      exact s l -- 2) и в красную армию




-- 2. Подпоследовательность сохраняет eventual-свойство
--
-- phi n — индекс элемента исходной последовательности,
-- который берётся в подпоследовательность.
--
-- Дано:
-- начиная с некоторого N последовательность u имеет свойство P;
-- phi никогда не отправляет индекс n ниже самого n:
-- phi n ≥ n.
--
-- Нужно доказать:
-- последовательность n ↦ u (phi n)
-- тоже начиная с некоторого номера имеет свойство P.
--
-- Смысл:
-- из исходного ∃ надо достать конкретный N
-- и понять, подходит ли он для подпоследовательности.
--
-- Можно использовать:
-- unfold, cases, Exists.intro, intro, exact,
-- применение hphi и исходного свойства,
-- le_trans.

example
    (u : ℕ → ℝ)
    (P : ℝ → Prop)
    (phi : ℕ → ℕ)
    (hphi : ∀ n : ℕ, n ≤ phi n)
    (h : Eventually u P) :
    Eventually (fun n => u (phi n)) P := by
  unfold Eventually at *
  cases h with
  | intro N h =>
  apply Exists.intro N
  intro n hn
  have S := h n hn



-- 3. Промежуточная вершина и транзитивность
--
-- Дано:
-- Reachable транзитивно;
-- существует вершина m такая, что
-- a достижима до m,
-- а m достижима до b;
-- b достижима до c.
--
-- Нужно доказать:
-- существует вершина m такая, что
-- a достижима до m,
-- а m достижима до c.
--
-- Здесь m уже содержится в исходном ∃.
--
-- Можно использовать:
-- cases, Exists.intro, constructor,
-- .1, .2, exact,
-- применение trans.

example {V : Type}
    (Reachable : V → V → Prop)
    (trans :
      ∀ x y z : V,
        Reachable x y →
        Reachable y z →
        Reachable x z)
    (a b c : V)
    (hmid :
      ∃ m : V,
        Reachable a m ∧ Reachable m b)
    (hbc : Reachable b c) :
    ∃ m : V,
      Reachable a m ∧ Reachable m c := by
  



-- 4. Общий потомок в ориентированном графе
--
-- CommonDescendant Reachable a b означает:
-- существует вершина c,
-- достижимая и из a, и из b.
--
-- Дано:
-- у a и b есть общий потомок;
-- из любой вершины c можно перейти дальше в некоторую d;
-- Reachable транзитивно.
--
-- Нужно доказать:
-- у a и b существует общий потомок,
-- который находится хотя бы на один шаг дальше исходного.
--
-- Здесь будут два разных ∃:
-- сначала надо извлечь существующий c,
-- затем из c получить существующий d.
--
-- Можно использовать:
-- unfold, cases, Exists.intro, constructor,
-- .1, .2, exact,
-- применение next и trans.

def CommonDescendant {V : Type}
    (Reachable : V → V → Prop)
    (a b : V) : Prop :=
  ∃ c : V,
    Reachable a c ∧ Reachable b c

example {V : Type}
    (Reachable : V → V → Prop)
    (trans :
      ∀ x y z : V,
        Reachable x y →
        Reachable y z →
        Reachable x z)
    (next :
      ∀ c : V,
        ∃ d : V, Reachable c d)
    (a b : V)
    (h : CommonDescendant Reachable a b) :
    CommonDescendant Reachable a b := by
  sorry



-- 5. Завершившийся запуск алгоритма сохраняет инвариант
--
-- Run s t означает:
-- из состояния s алгоритм может дойти до состояния t.
--
-- Дано:
-- существует конечное состояние t,
-- достижимое из начального состояния s;
-- это состояние помечено Done;
-- любое состояние, достижимое из s, удовлетворяет Inv.
--
-- Нужно доказать:
-- существует конечное состояние t,
-- которое одновременно Done и удовлетворяет Inv.
--
-- Здесь конкретное t уже находится внутри hfinish.
--
-- Можно использовать:
-- cases, Exists.intro, constructor,
-- .1, .2, exact,
-- применение invariant.

example {State : Type}
    (Run : State → State → Prop)
    (Done Inv : State → Prop)
    (s : State)
    (hfinish :
      ∃ t : State,
        Run s t ∧ Done t)
    (invariant :
      ∀ t : State,
        Run s t →
        Inv t) :
    ∃ t : State,
      Done t ∧ Inv t := by
  sorry



-- 6. Корень функции переносится по импликации
--
-- HasRoot f означает:
-- существует x такой, что f x = 0.
--
-- Дано:
-- любой корень f является корнем g;
-- у f существует корень.
--
-- Нужно доказать:
-- у g существует корень.
--
-- Существующий x имеет здесь нормальный смысл:
-- это конкретная точка, где функция обращается в ноль.
--
-- Можно использовать:
-- unfold, cases, Exists.intro, exact,
-- применение hroots к конкретному x.

def HasRoot (f : ℝ → ℝ) : Prop :=
  ∃ x : ℝ, f x = 0

example
    (f g : ℝ → ℝ)
    (hroots :
      ∀ x : ℝ,
        f x = 0 →
        g x = 0)
    (hf : HasRoot f) :
    HasRoot g := by
  sorry



-- 7. Локальное ε-δ свойство переносится на более слабое требование
--
-- LocalControl f x₀ ε означает:
-- существует δ > 0 такое, что для всех x
-- внутри δ-окрестности x₀
-- выполняется |f x - f x₀| ≤ ε.
--
-- Дано:
-- для ε₁ такое δ существует;
-- любое значение, попадающее в ε₁,
-- автоматически попадает и в ε₂.
--
-- Нужно доказать:
-- для ε₂ тоже существует подходящее δ.
--
-- Здесь ∃ означает конкретный радиус δ.
-- Новый радиус искать необязательно.
--
-- Можно использовать:
-- unfold, cases, Exists.intro, constructor,
-- intro, .1, .2, exact,
-- применение hrelax.

def LocalControl
    (f : ℝ → ℝ)
    (x₀ ε : ℝ) : Prop :=
  ∃ δ : ℝ,
    δ > 0 ∧
    ∀ x : ℝ,
      |x - x₀| ≤ δ →
      |f x - f x₀| ≤ ε

example
    (f : ℝ → ℝ)
    (x₀ ε₁ ε₂ : ℝ)
    (h : LocalControl f x₀ ε₁)
    (hrelax :
      ∀ x : ℝ,
        |f x - f x₀| ≤ ε₁ →
        |f x - f x₀| ≤ ε₂) :
    LocalControl f x₀ ε₂ := by
  sorry
