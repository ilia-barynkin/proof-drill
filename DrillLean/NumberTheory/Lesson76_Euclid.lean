import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.NumberTheory.Lesson76

/-!
Урок 76. Евклид: простой делитель за любой границей

Цель: получить бесконечность простых из простого делителя n!+1.
Предпосылки: №72, №74. Минимальный мост к Finset: конечное множество,
mem_prod, sup id, принадлежность. Подробности — №79–80.
Готовый exists_prime_factor ниже читаем как образец сильной индукции:
ih применим к любому m<n. Его доказательство не требуется заучивать.
Новые имена Finset: s.sup id — верхняя граница элементов, ∏ — произведение.

Источник: Mathematics in Lean, разделы 5.3.
Разбор и рисунки: README.md; точные леммы: Cheatsheet.md.
Прочитай примеры, затем сам напиши сигнатуры theorem и доказательства.
-/

#check Nat.strong_induction_on
#check Nat.prime_def_lt
#check Nat.dvd_factorial
#check Nat.dvd_sub
#check Finset.le_sup
#check Finset.dvd_prod_of_mem

theorem two_le {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  cases m; contradiction
  case succ m =>
    cases m; contradiction
    repeat apply Nat.succ_le_succ
    apply zero_le

theorem exists_prime_factor {n : Nat} (h : 2 ≤ n) : ∃ p : Nat, p.Prime ∧ p ∣ n := by
  by_cases np : n.Prime
  · use n, np
  induction' n using Nat.strong_induction_on with n ih
  rw [Nat.prime_def_lt] at np
  push Not at np
  rcases np h with ⟨m, mltn, mdvdn, mne1⟩
  have : m ≠ 0 := by
    intro mz
    rw [mz, zero_dvd_iff] at mdvdn
    linarith
  have mgt2 : 2 ≤ m := two_le this mne1
  by_cases mp : m.Prime
  · use m, mp
  · rcases ih m mltn mgt2 mp with ⟨p, pp, pdvd⟩
    use p, pp
    apply pdvd.trans mdvdn


example {p : ℕ} (hp : p.Prime) : ¬ p ∣ 1 := by
  intro h
  have := Nat.le_of_dvd (by omega : 0<1) h
  have := hp.two_le
  omega

/- 1. factorial_obstruction
Дано:
  {p n : ℕ} (hp : p.Prime) (h : p ∣ Nat.factorial n+1)
Докажи:
  n < p

-/
-- Моё прочтение:
-- Здесь напиши theorem factorial_obstruction с собственными параметрами и доказательством.

/- 2. euclid_unbounded
Дано:
  (n : ℕ)
Докажи:
  ∃ p : ℕ, n < p ∧ p.Prime
Используй подготовленный exists_prime_factor и своё factorial_obstruction.
-/
-- Моё прочтение:
-- Здесь напиши theorem euclid_unbounded с собственными параметрами и доказательством.

/- 3. escape_finset
Дано:
  (s : Finset ℕ)
Докажи:
  ∃ p : ℕ, p.Prime ∧ p ∉ s
Из неограниченности получи формулировку через произвольное конечное множество.
-/
-- Моё прочтение:
-- Здесь напиши theorem escape_finset с собственными параметрами и доказательством.

/- 4. product_plus_one_escape
Дано:
  (s : Finset ℕ) {p : ℕ} (hp : p.Prime) (hd : p ∣ (∏ i ∈ s, i)+1)
Докажи:
  p ∉ s
Альтернативный механизм Евклида через произведение; s не обязано состоять из простых.
-/
-- Моё прочтение:
-- Здесь напиши theorem product_plus_one_escape с собственными параметрами и доказательством.

/- Проверка по памяти: Чем «для каждого n найдётся p>n» отличается по типу от «вне каждого Finset есть p»? -/

end DrillLean.NumberTheory.Lesson76
