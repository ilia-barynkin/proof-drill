import Mathlib

-- Пример нового синтаксиса:
example
    (x y c : ℝ)
    (hxy : x < y)
    (hc : 0 < c) :
    x - c < y := by
  linarith


/-
  Сегодня пока оставляем предел в явном ε–N виде.
  Так математическая структура ещё видна глазами.

  SeqLimit u L означает:

    для любого ε > 0
    существует N,
    после которого u n лежит между L - ε и L + ε.
-/

def SeqLimit
    (u : ℕ → ℝ)
    (L : ℝ) : Prop :=
  ∀ ε : ℝ,
    ε > 0 →
    ∃ N : ℕ,
      ∀ n : ℕ,
        n ≥ N →
        L - ε < u n ∧
        u n < L + ε


/- ============================================================
   1. Постоянная последовательность
   ============================================================

Дано:
  u n = c для всех n.

Нужно доказать:
  u → c.

Это первый уже настоящий proof определения предела.
N можешь выбрать сам.

Для арифметических неравенств используй linarith.
-/

example
    (c : ℝ) :
    SeqLimit (fun _ : ℕ => c) c := by
    unfold SeqLimit at *
    intro ε a
    apply Exists.intro 1
    intro n b
    simp
    exact a



/- ============================================================
   2. Из предела получить только верхнюю оценку
   ============================================================

Дано:
  u → L.

Нужно доказать:
  для любого ε > 0 существует N,
  после которого

      u n < L + ε.

То есть из полного ε-окна вытащить только одну его половину.
-/

example
    (u : ℕ → ℝ)
    (L : ℝ)
    (h : SeqLimit u L) :
    ∀ ε : ℝ,
      ε > 0 →
      ∃ N : ℕ,
        ∀ n : ℕ,
          n ≥ N →
          u n < L + ε := by
  intro ε a
  unfold SeqLimit at *
  have x := h ε a
  cases x with
  | intro N h' =>
  apply Exists.intro N
  intro n hn
  have bounds := h' n hn
  cases bounds with
  | intro left right =>
    linarith



/- ============================================================
   3. Более широкое ε-окно
   ============================================================

Дано:
  u → L.

Нужно доказать:
  для любого ε > 0 существует N,
  после которого

      L - 2ε < u n < L + 2ε.

Из определения ты умеешь получить более узкое окно
L - ε < u n < L + ε.

Здесь пригодится linarith.
-/

example
    (u : ℕ → ℝ)
    (L : ℝ)
    (h : SeqLimit u L) :
    ∀ ε : ℝ,
      ε > 0 →
      ∃ N : ℕ,
        ∀ n : ℕ,
          n ≥ N →
          L - 2 * ε < u n ∧
          u n < L + 2 * ε := by
  unfold SeqLimit at *
  intro ε a
  have bnds := h ε a
  cases bnds with
  | intro N hN =>
  simp
  apply Exists.intro N
  intro n hn
  specialize hN n hn
  cases hN with
  | intro left right
  constructor
  · linarith
  · linarith



/- ============================================================
   4. Сдвиг последовательности
   ============================================================

Дано:
  u → L.

Нужно доказать:
  последовательность

      u n + c

  стремится к

      L + c.

Момент N менять не требуется:
если u n попал в ε-окно около L,
то u n + c попадает в такое же окно около L + c.

Арифметику можно отдать linarith.
-/

example
    (u : ℕ → ℝ)
    (L c : ℝ)
    (h : SeqLimit u L) :
    SeqLimit
      (fun n => u n + c)
      (L + c) := by
  intro ε a
  have bnds := h ε a
  simp_all
  cases bnds with
  | intro N hn
  apply Exists.intro N
  intro n hnn
  specialize hn n hnn
  constructor
  · linarith
  · linarith


/- ============================================================
   5. Предел противоположной последовательности
   ============================================================

Дано:
  u → L.

Нужно доказать:

      -u → -L.

Обрати внимание:
нижняя оценка для -u получится из верхней оценки для u,
а верхняя — из нижней.

Здесь тоже можно использовать linarith.
-/

example
    (u : ℕ → ℝ)
    (L : ℝ)
    (h : SeqLimit u L) :
    SeqLimit
      (fun n => -(u n))
      (-L) := by
      intros ε  a
      specialize h ε a
      cases h with
      |intro N h =>
      simp_all
      apply Exists.intro N
      intros n hn
      specialize h n hn
      rcases h with ⟨left, right⟩
      constructor
      · linarith
      · linarith



/- ============================================================
   6. Среднее с константой
   ============================================================

Дано:
  u → L.

Нужно доказать:

      (u n + c) / 2  →  (L + c) / 2.

Это уже чуть содержательнее.

Из

      L - ε < u n < L + ε

следует даже более сильная оценка для среднего,
чем требует определение предела.

Не надо вычислять новый N.
Линейную арифметику с делением на 2 умеет linarith.
-/

example
    (u : ℕ → ℝ)
    (L c : ℝ)
    (h : SeqLimit u L) :
    SeqLimit
      (fun n => (u n + c) / 2)
      ((L + c) / 2) := by
  intro ε hn
  specialize h ε hn
  rcases h with ⟨N, hN⟩
  apply Exists.intro N
  intros n a
  specialize hN n a
  simp_all
  constructor
  · linarith
  · linarith
