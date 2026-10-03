import Mathlib

open Filter
open scoped Topology

def SeqTendsTo
    (u : ℕ → ℝ)
    (L : ℝ) : Prop :=
  Tendsto u atTop (𝓝 L)


/- ============================================================
   1. Постоянная последовательность
   ============================================================

Докажи:

    c, c, c, c, ...

стремится к c.

Здесь не надо снова вручную раскрывать ε–N.

Новая библиотечная лемма:

    tendsto_const_nhds

Она говорит, что постоянная функция стремится
к своему постоянному значению.
-/

example
    (c : ℝ) :
    SeqTendsTo (fun _ : ℕ => c) c := by
  apply tendsto_const_nhds


/- ============================================================
   2. Сдвиг предела
   ============================================================

Дано:

    u n → L.

Докажи:

    u n + c → L + c.

Для этого сегодня используй библиотечную лемму

    Filter.Tendsto.add_const

Посмотри её тип через #check и примени к h.
-/

#check Filter.Tendsto.add_const

example
    (u : ℕ → ℝ)
    (L c : ℝ)
    (h : SeqTendsTo u L) :
    SeqTendsTo
      (fun n => u n + c)
      (L + c) := by
  apply Filter.Tendsto.add_const
  exact h



/- ============================================================
   3. Противоположная последовательность
   ============================================================

Дано:

    u n → L.

Докажи:

    -u n → -L.

У Tendsto есть библиотечная лемма

    Filter.Tendsto.neg
-/

#check Filter.Tendsto.neg

example
    (u : ℕ → ℝ)
    (L : ℝ)
    (h : SeqTendsTo u L) :
    SeqTendsTo
      (fun n => -(u n))
      (-L) := by
  apply Filter.Tendsto.neg
  exact h


/- ============================================================
   4. Сумма двух сходящихся последовательностей
   ============================================================

Дано:

    u n → A
    v n → B.

Докажи:

    u n + v n → A + B.

Здесь используй:

    Filter.Tendsto.add
-/

#check Filter.Tendsto.add

example
    (u v : ℕ → ℝ)
    (A B : ℝ)
    (hu : SeqTendsTo u A)
    (hv : SeqTendsTo v B) :
    SeqTendsTo
      (fun n => u n + v n)
      (A + B) := by
  apply Filter.Tendsto.add
  exact hu
  exact hv



/- ============================================================
   5. Разность двух сходящихся последовательностей
   ============================================================

Дано:

    u n → A
    v n → B.

Докажи:

    u n - v n → A - B.

Тут уже не даю отдельную новую лемму.

Можно собрать доказательство из того,
что было в задачах 3 и 4.
-/

example
    (u v : ℕ → ℝ)
    (A B : ℝ)
    (hu : SeqTendsTo u A)
    (hv : SeqTendsTo v B) :
    SeqTendsTo
      (fun n => u n - v n)
      (A - B) := by
  apply Filter.Tendsto.add
  exact hu
  apply Filter.Tendsto.neg
  exact hv
