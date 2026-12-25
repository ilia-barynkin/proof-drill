import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.C05_NumberTheory.Lesson079

/-!
Урок 79. Евклид: простой делитель за любой границей

Цель: понять подготовительные утверждения о существовании простого делителя
и читать сильную индукцию. Предпосылки: №75, №77; конечные множества
будут подробно разобраны в №81–82.

В утверждении ∃ p, p.Prime ∧ p ∣ n требуется выбрать одно натуральное p,
затем доказать два свойства именно этого числа. Само p — свидетель;
доказательства простоты и делимости подтверждают допустимость выбора.

Обычная индукция использует предыдущее число. При сильной индукции
для текущего n доступны результаты для всех m < n. Чтобы применить ih,
нужно предъявить конкретное m и доказательство его меньшего размера.
Дополнительные условия утверждения о m также остаются обязательными.

Finset ℕ — тип конечных множеств натуральных чисел. Для s : Finset ℕ
выражение ∏ i ∈ s, i обозначает произведение элементов; s.sup id —
их максимум с исходным значением 0 для пустого множества. Здесь id k = k:
мы берём верхнюю границу самих чисел, а не значений другой функции.
Подготовленные доказательства ниже можно читать по блокам, проверяя типы ih.


Источник: Mathematics in Lean. Разбор и рисунки: README.md; опорные леммы: Cheatsheet.md.
В заданиях самостоятельно запиши сигнатуры theorem и доказательства.
-/

-- Чтобы доказать P n, достаточно для произвольного n построить P n
-- при условии ∀ m < n, P m. Это условие становится гипотезой сильной индукции.
#check' Nat.strong_induction_on
-- Для p : ℕ простота равносильна 2 ≤ p и утверждению, что любой
-- делитель m < p равен 1. Все ограничения относятся к одному и тому же m.
#check' Nat.prime_def_lt
-- Из 0 < m и m ≤ n получается m ∣ n.factorial.
-- Теорема требует обе границы для m.
#check' Nat.dvd_factorial
-- Из k ∣ m и k ∣ n получаем k ∣ m-n. Здесь разность натуральная;
-- если вычитаемое больше, результат обрезается до нуля.
#check' Nat.dvd_sub
-- При hk : k ∈ s даёт f k ≤ s.sup f. Для f = id это k ≤ s.sup id;
-- доказательство принадлежности связывает элемент с данным конечным множеством.
#check' Finset.le_sup
-- При функции f и hk : k ∈ s получает f k ∣ ∏ i ∈ s, f i:
-- значение в одном из индексов является множителем всего произведения.
#check' Finset.dvd_prod_of_mem

-- Даны h0 : m ≠ 0 и h1 : m ≠ 1. Разбор натурального m отбрасывает
-- случаи 0 и 1 как противоречащие условиям. В оставшемся случае m имеет вид
-- succ (succ k): два применения succ_le_succ сводят 2 ≤ m к 0 ≤ k.
theorem two_le {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  cases m; contradiction
  case succ m =>
    cases m; contradiction
    repeat apply Nat.succ_le_succ
    apply zero_le

-- Ищем число p вместе с доказательствами простоты и делимости n.
-- Если np : n.Prime, подходит само n. В оставшейся ветви np : ¬n.Prime
-- сильная индукция позволяет использовать результат для любого меньшего числа.
theorem exists_prime_factor {n : Nat} (h : 2 ≤ n) : ∃ p : Nat, p.Prime ∧ p ∣ n := by
  by_cases np : n.Prime
  · use n, np
  induction' n using Nat.strong_induction_on with n ih
  -- prime_def_lt характеризует простое число через отсутствие нетривиальных
  -- делителей ниже него. После push Not отрицание этой характеристики даёт
  -- существование m < n с m ∣ n и m ≠ 1, поскольку 2 ≤ n уже известно.
  rw [Nat.prime_def_lt] at np
  push Not at np
  rcases np h with ⟨m, mltn, mdvdn, mne1⟩
  -- Проверяем, что найденный делитель не нуль. При m = 0 условие m ∣ n
  -- после zero_dvd_iff заставило бы n = 0, что противоречит h : 2 ≤ n.
  have : m ≠ 0 := by
    intro mz
    rw [mz, zero_dvd_iff] at mdvdn
    linarith
  -- Имя this ссылается на только что доказанное m ≠ 0. Вместе с mne1
  -- оно удовлетворяет двум условиям two_le; теперь меньший m не меньше двух.
  have mgt2 : 2 ≤ m := two_le this mne1
  -- Если m простое, оно само является требуемым делителем n. Иначе
  -- ih применяется к m, доказательству mltn : m < n и оставшимся условиям.
  by_cases mp : m.Prime
  · use m, mp
  · rcases ih m mltn mgt2 mp with ⟨p, pp, pdvd⟩
    -- Получены p, pp : p.Prime и pdvd : p ∣ m. Выбираем тот же p;
    -- делимость n следует по транзитивности из p ∣ m и mdvdn : m ∣ n.
    use p, pp
    apply pdvd.trans mdvdn


-- Дано hp : p.Prime; нужно отрицание делимости единицы.
-- intro h принимает предполагаемое p ∣ 1, после чего цель — False.
example {p : ℕ} (hp : p.Prime) : ¬ p ∣ 1 := by
  intro h
  -- Положительность 1 и h позволяют получить p ≤ 1 по Nat.le_of_dvd.
  -- Имя this присваивается этому новому доказательству.
  have := Nat.le_of_dvd (by omega : 0<1) h
  -- Простота даёт также 2 ≤ p. Предыдущее неравенство остаётся в контексте;
  -- omega обнаруживает несовместимость границ 2 ≤ p ≤ 1 и доказывает False.
  have := hp.two_le
  omega

theorem factorial_obstruction
  {p n : ℕ} (hp : p.Prime) (h : p ∣ Nat.factorial n+1) :
  n < p := by
  obtain ⟨hl, hr⟩ := Nat.prime_def_lt.mp hp
  by_contra! hc
  have h_dvd_fact := @Nat.dvd_factorial p n ?_ hc
  have h_dvd_sub := Nat.dvd_sub h h_dvd_fact
  conv at h_dvd_sub =>
    pattern n.factorial + _ - _
    simp
  rw [Nat.dvd_one] at h_dvd_sub
  linarith
  linarith

--Используй подготовленный exists_prime_factor и своё factorial_obstruction.
theorem euclid_unbounded
  (n : ℕ):
  ∃ p : ℕ, n < p ∧ p.Prime := by
  have : 2 ≤ n.factorial + 1 := by
    grind
  obtain ⟨p, hp, hr⟩ := @exists_prime_factor (n.factorial + 1) this
  have h_fo := @factorial_obstruction p n hp hr
  apply Exists.intro p
  simp [h_fo]
  simp [hp]

-- Из неограниченности получи формулировку через произвольное конечное множество.

theorem escape_finset
  (s : Finset ℕ) :
  ∃ p : ℕ, p.Prime ∧ p ∉ s := by
  set n := s.sup id with hn
  obtain ⟨p, hnp, h_ppr⟩ := euclid_unbounded n
  by_contra! hc
  specialize hc p h_ppr
  have := Finset.le_sup (f := id) hc
  simp at this
  rw [hn.symm] at this
  linarith

--Альтернативный механизм Евклида через произведение; s не обязано состоять из простых.
theorem product_plus_one_escape
  (s : Finset ℕ) {p : ℕ} (hp : p.Prime) (hd : p ∣ (∏ i ∈ s, i)+1) :
  p ∉ s := by
  by_contra! hc
  have := Finset.dvd_prod_of_mem (f := id) hc
  simp at this
  have := Nat.dvd_sub hd this
  simp at this
  obtain ⟨hplt2⟩ := @Nat.prime_def_lt.mp hp
  linarith




/- Проверка по памяти: Чем «для каждого n найдётся p>n» отличается по типу от «вне каждого Finset есть p»? -/

end DrillLean.C05_NumberTheory.Lesson079
