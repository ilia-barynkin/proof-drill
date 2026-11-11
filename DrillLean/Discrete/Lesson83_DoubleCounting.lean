import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.Discrete.Lesson83

/-!
Урок 83. Двойной подсчёт и принцип Дирихле

Цель: считать пары двумя способами и извлекать столкновение в одном слое.
Предпосылки: №80–82; Finset.filter, суммы, ∃, Nat.Coprime.
В отношении r:α→β→Prop левая степень считает b, правая — a.
Слои функции u↦u/2 разбивают range (2*n) на пары соседних чисел.
В этом уроке classical нужен только для конечных фильтров по произвольному r.

Источник: Mathematics in Lean, разделы 6.2.
Разбор и рисунки: README.md; точные леммы: Cheatsheet.md.
Прочитай примеры, затем сам напиши сигнатуры theorem и доказательства.
-/

#check Finset.sum_comm
#check Finset.sum_le_sum
#check Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
#check Finset.one_lt_card
#check Nat.coprime_self_add_right

example {α β : Type*} (s : Finset α) (t : Finset β) (r : α→β→Prop) [DecidableRel r] :
    (∑ a∈s, (t.filter (r a)).card) = ∑ b∈t, (s.filter (fun a => r a b)).card := by
  classical
  calc (∑ a∈s, (t.filter (r a)).card)
      = ∑ a∈s, ∑ b∈t, if r a b then 1 else 0 := by simp
    _ = ∑ b∈t, ∑ a∈s, if r a b then 1 else 0 := Finset.sum_comm
    _ = ∑ b∈t, (s.filter (fun a => r a b)).card := by simp
theorem consecutive_coprime (m : ℕ) : Nat.Coprime m (m+1) := by
  simp [Nat.coprime_self_add_right]

/- 1. three_to_one
Дано:
  {α β : Type*} (s : Finset α) (t : Finset β) (r : α→β→Prop) [DecidableRel r] (hl : ∀ a∈s, 3≤(t.filter (r a)).card) (hr : ∀ b∈t, (s.filter (fun a => r a b)).card≤1)
Докажи:
  3*s.card ≤ t.card

-/
-- Моё прочтение:
-- Здесь напиши theorem three_to_one с собственными параметрами и доказательством.

/- 2. crowded_half
Дано:
  {n : ℕ} (A : Finset ℕ) (hA : A.card=n+1) (hr : A⊆Finset.range (2*n))
Докажи:
  ∃ t∈Finset.range n, 1<(A.filter (fun u => u/2=t)).card

-/
-- Моё прочтение:
-- Здесь напиши theorem crowded_half с собственными параметрами и доказательством.

/- 3. same_half_neighbors
Дано:
  {m k : ℕ} (h : m≠k) (heq : m/2=k/2)
Докажи:
  m=k+1 ∨ k=m+1
Явно раскрой смысл деления на 2; omega разрешена.
-/
-- Моё прочтение:
-- Здесь напиши theorem same_half_neighbors с собственными параметрами и доказательством.

/- 4. coprime_pair
Дано:
  {n : ℕ} (A : Finset ℕ) (hA : A.card=n+1) (hr : A⊆Finset.range (2*n))
Докажи:
  ∃ m∈A, ∃ k∈A, m≠k ∧ Nat.Coprime m k
Синтез: можно использовать crowded_half и same_half_neighbors.
-/
-- Моё прочтение:
-- Здесь напиши theorem coprime_pair с собственными параметрами и доказательством.

/- Проверка по памяти: Какие пары считает двойная сумма? Почему нужны разные m,k, если Coprime 1 1 тоже верно? -/

end DrillLean.Discrete.Lesson83
