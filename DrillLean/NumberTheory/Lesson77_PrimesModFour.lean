import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.NumberTheory.Lesson77

/-!
Урок 77. Продвинутый разбор: простые с остатком 3 при делении на 4

Цель: проследить подготовленное длинное доказательство, связывая каждый
вспомогательный результат с данными следующего шага. Предпосылки: №76
и операции Finset из №79–80; урок можно отложить до их изучения.

Для n : ℕ выражение n % 4 — остаток от деления; равенство n % 4 = 3
является утверждением об этом числе. Цель вида ∃ p > n, p.Prime ∧ p % 4 = 3
требует одного p, превышающего заданную границу, и подтверждения обоих свойств.

Ниже расположены уже доказанные вспомогательные теоремы. Одни связывают
делимость с конечным произведением, другие переводят ограниченность чисел
в наличие конечного множества, третьи сохраняют нужный остаток при поиске
простого делителя. Последнее доказательство использует их как готовые шаги.

Для Q : ℕ → Prop выражение Q k — утверждение о числе k. Квадратные скобки
[DecidablePred Q] требуют, чтобы Lean мог получить решение Q k для каждого k:
доказательство Q k либо его отрицания. Эти данные нужны для построения filter Q.
Классический экземпляр позволяет делать это логически, без вычислимого теста.
Задания после подготовленного текста не требуют воспроизвести весь аргумент.

В комментариях знак ⊢ обозначает текущую цель; имена с типами показывают,
какие объекты и доказательства уже доступны.
Источник: Mathematics in Lean. Разбор и рисунки: README.md; опорные леммы: Cheatsheet.md.
В заданиях самостоятельно запиши сигнатуры theorem и доказательства.
-/

-- Остаток a*b по n равен остатку произведения a%n и b%n.
-- Теорема переводит вопрос о произвольных числах к их остаткам.
#check Nat.mul_mod
-- При 0 < n и 1 < k получаем n/k < n. Эти условия обеспечивают
-- строгое уменьшение, необходимое для применения сильной индукции.
#check Nat.div_lt_self
-- Из n ∣ m получает m/n ∣ m: точное частное само делит исходное число.
#check Nat.div_dvd_of_dvd
-- a ∈ s.erase b ↔ a ≠ b ∧ a ∈ s. После удаления b остаются
-- именно прежние элементы, отличные от b; равенство элементов должно быть разрешимо.
#check Finset.mem_erase
-- a ∈ s.filter Q ↔ a ∈ s ∧ Q a. Принадлежность отфильтрованному
-- множеству подтверждает одновременно исходную принадлежность и условие отбора.
#check Finset.mem_filter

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

-- Даны простые p и q с p ∣ q. У простого q делитель равен 1 либо q.
-- Первый вариант несовместим с 2 ≤ p; во втором уже имеется требуемое p = q.
theorem prime_eq_of_dvd {p q : ℕ}
      (prime_p : Nat.Prime p) (prime_q : Nat.Prime q) (h : p ∣ q) :
    p = q := by
  cases prime_q.eq_one_or_self_of_dvd _ h
  · linarith [prime_p.two_le]
  assumption

-- Цель связывает делимость произведения с принадлежностью конечному набору
-- простых. h₀ подтверждает простоту каждого элемента s, h₁ — делимость произведения.
-- Индукция по s отделяет пустое множество от добавления нового элемента a.
theorem mem_of_dvd_prod_primes {s : Finset ℕ} {p : ℕ} (prime_p : p.Prime) :
    (∀ n ∈ s, Nat.Prime n) → (p ∣ ∏ n ∈ s, n) → p ∈ s := by
  intro h₀ h₁
  induction' s using Finset.induction_on with a s ans ih
  -- В пустом множестве произведение равно 1. Условие делимости заставляет
  -- простой p быть не больше 1, что противоречит prime_p.two_le.
  · simp at h₁
    linarith [prime_p.two_le]
  -- В непустом шаге ans : a ∉ s позволяет раскрыть произведение вставки.
  -- h₀ превращается в простоту a и всех элементов s; h₁ — в p ∣ a или
  -- p ∣ произведение по s. Принадлежность insert также имеет два варианта.
  simp [Finset.prod_insert ans, prime_p.dvd_mul] at h₀ h₁
  rw [mem_insert]
  rcases h₁ with h₁ | h₁
  -- В ветви p ∣ a достаточно равенства p = a: оба числа простые,
  -- поэтому подходит prime_eq_of_dvd. В другой ветви ih даёт p ∈ s.
  · left
    exact prime_eq_of_dvd prime_p h₀.1 h₁
  right
  exact ih h₀.2 h₁

-- Из конечного s, содержащего все k со свойством Q, строится числовая граница.
-- rintro извлекает s и hs; выбирается s.sup id + 1. Для каждого Qk
-- условие hs k Qk даёт k ∈ s, затем le_sup даёт k ≤ s.sup id.
theorem bounded_of_ex_finset (Q : ℕ → Prop) :
    (∃ s : Finset ℕ, ∀ k, Q k → k ∈ s) → ∃ n, ∀ k, Q k → k < n := by
  rintro ⟨s, hs⟩
  use s.sup id + 1
  intro k Qk
  apply Nat.lt_succ_of_le
  show id k ≤ s.sup id
  apply le_sup (hs k Qk)

-- Даны граница n и правило hn : ∀ k, Q k → k ≤ n.
-- Выбирается range (n+1), отфильтрованный по Q. Принадлежность этому набору
-- означает k ≤ n и Q k; ограничение hn показывает, что условие границы
-- автоматически выполнено для каждого Q k. Это и сопоставляет simpa.
theorem ex_finset_of_bounded (Q : ℕ → Prop) [DecidablePred Q] :
    (∃ n, ∀ k, Q k → k ≤ n) → ∃ s : Finset ℕ, ∀ k, Q k ↔ k ∈ s := by
  rintro ⟨n, hn⟩
  use (range (n + 1)).filter Q
  intro k
  simpa using hn k

-- revert h возвращает условие о произведении в цель-импликацию.
-- После mul_mod достаточно перебрать остатки каждого множителя: mod_lt
-- ограничивает их числами 0,1,2,3, а interval_cases создаёт эти случаи.
-- simp проверяет арифметику каждой ветви; -Nat.mul_mod_mod исключает
-- обратное упрощение, которое помешало бы сохранить нужную форму остатков.
theorem mod_4_eq_3_or_mod_4_eq_3 {m n : ℕ} (h : m * n % 4 = 3) : m % 4 = 3 ∨ n % 4 = 3 := by
  revert h
  rw [Nat.mul_mod]
  have : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  interval_cases m % 4 <;> simp [-Nat.mul_mod_mod]
  have : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases n % 4 <;> simp

-- Чтобы применить two_le, нужны n ≠ 0 и n ≠ 1.
-- В каждой из двух целей предполагается соответствующее равенство neq;
-- подстановка в h даёт неверное числовое равенство остатков, которое отвергает norm_num.
theorem two_le_of_mod_4_eq_3 {n : ℕ} (h : n % 4 = 3) : 2 ≤ n := by
  apply two_le <;>
    · intro neq
      rw [neq] at h
      norm_num at h

-- Цель — два факта о частном n/m. constructor разделяет «и».
-- Первый факт следует из точной делимости h₀. Для второго div_lt_self
-- требует 0 < n и 1 < m: они следуют из h₂ : m < n и h₁ : 2 ≤ m.
theorem aux {m n : ℕ} (h₀ : m ∣ n) (h₁ : 2 ≤ m) (h₂ : m < n) : n / m ∣ n ∧ n / m < n := by
  constructor
  · exact Nat.div_dvd_of_dvd h₀
  exact Nat.div_lt_self (lt_of_le_of_lt zero_le h₂) h₁

-- Теперь ищется простой делитель с сохранением остатка 3. В простом случае
-- подходит n. В непростом случае сильная индукция даёт результат для меньших
-- чисел, но применять ih можно только к числу с тем же требуемым остатком.
theorem exists_prime_factor_mod_4_eq_3 {n : Nat} (h : n % 4 = 3) :
    ∃ p : Nat, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  by_cases np : n.Prime
  · use n
  induction' n using Nat.strong_induction_on with n ih
  rw [Nat.prime_def_lt] at np
  push Not at np
  rcases np (two_le_of_mod_4_eq_3 h) with ⟨m, mltn, mdvdn, mne1⟩
  have mge2 : 2 ≤ m := by
    apply two_le _ mne1
    intro mz
    rw [mz, zero_dvd_iff] at mdvdn
    linarith
  -- Точная делимость mdvdn позволяет восстановить n как произведение m и n/m.
  -- Поэтому утверждение об остатке произведения переносится с n на эту пару множителей.
  have neq : m * (n / m) = n := Nat.mul_div_cancel' mdvdn
  have : m % 4 = 3 ∨ n / m % 4 = 3 := by
    apply mod_4_eq_3_or_mod_4_eq_3
    rw [neq, h]
  -- Полученная дизъюнкция указывает, какой множитель имеет остаток 3.
  -- В первой ветви используется m < n; во второй — уменьшение n/m из aux.
  -- Если выбранный множитель прост, он подходит сам; иначе ih возвращает
  -- его простой делитель, а транзитивность переносит делимость на исходное n.
  rcases this with h1 | h1
  · by_cases mp : m.Prime
    · use m
    rcases ih m mltn h1 mp with ⟨p, pp, pdvd, p4eq⟩
    use p
    exact ⟨pp, pdvd.trans mdvdn, p4eq⟩
  obtain ⟨nmdvdn, nmltn⟩ := aux mdvdn mge2 mltn
  by_cases nmp : (n / m).Prime
  · use n / m
  rcases ih (n / m) nmltn h1 nmp with ⟨p, pp, pdvd, p4eq⟩
  use p
  exact ⟨pp, pdvd.trans nmdvdn, p4eq⟩

-- Финальная теорема утверждает существование нужного простого за каждой границей.
-- by_contra и push Not преобразуют отрицание в наличие границы n для всех
-- подходящих простых. ex_finset_of_bounded представляет их конечным множеством s.
theorem primes_mod_4_eq_3_infinite : ∀ n, ∃ p > n, Nat.Prime p ∧ p % 4 = 3 := by
  by_contra h
  push Not at h
  rcases h with ⟨n, hn⟩
  have : ∃ s : Finset Nat, ∀ p : ℕ, p.Prime ∧ p % 4 = 3 ↔ p ∈ s := by
    apply ex_finset_of_bounded
    use n
    contrapose! hn
    rcases hn with ⟨p, ⟨pp, p4⟩, pltn⟩
    exact ⟨p, pltn, pp, p4⟩
  rcases this with ⟨s, hs⟩
  -- Рассматривается уже записанное в коде число 4*P+3, где P — произведение
  -- элементов s после удаления 3. У него остаток 3, поэтому подготовленная
  -- теорема даёт простой делитель p с этим остатком. По hs такой p входит в s.
  have h₁ : ((4 * ∏ i ∈ erase s 3, i) + 3) % 4 = 3 := by
    rw [add_comm, Nat.add_mul_mod_self_left]
  rcases exists_prime_factor_mod_4_eq_3 h₁ with ⟨p, pp, pdvd, p4eq⟩
  have ps : p ∈ s := by
    rw [← hs p]
    exact ⟨pp, p4eq⟩
  -- Проверяется особый случай p = 3. Из делимости 4*P+3 получилась бы
  -- делимость P числом 3. Теорема о произведении простых тогда включила бы 3
  -- в s.erase 3, хотя erase удаляет этот элемент; simp обнаруживает противоречие.
  have pne3 : p ≠ 3 := by
    intro peq
    rw [peq, ← Nat.dvd_add_iff_left (dvd_refl 3)] at pdvd
    rw [Nat.prime_three.dvd_mul] at pdvd
    norm_num at pdvd
    have : 3 ∈ s.erase 3 := by
      apply mem_of_dvd_prod_primes Nat.prime_three _ pdvd
      intro n
      simp [← hs n]
      tauto
    simp at this
  -- Теперь p входит в s и отличается от 3, значит входит в s.erase 3.
  -- dvd_prod_of_mem даёт делимость P, затем dvd_trans переносит её на 4*P.
  -- Вычитание этого слагаемого из 4*P+3 даёт p ∣ 3. Простота обоих чисел
  -- заставляет p = 3, что противоречит только что доказанному pne3.
  have : p ∣ 4 * ∏ i ∈ erase s 3, i := by
    apply dvd_trans _ (dvd_mul_left _ _)
    apply dvd_prod_of_mem
    simp
    constructor <;> assumption
  have : p ∣ 3 := by
    convert Nat.dvd_sub pdvd this
    simp
  have : p = 3 := by
    apply prime_eq_of_dvd pp Nat.prime_three this
  contradiction



/- 1. three_mod_four_is_odd
Дано:
  {n : ℕ} (h : n%4=3)
Докажи:
  n%2=1

-/
-- Моё прочтение:
-- Здесь напиши theorem three_mod_four_is_odd с собственными параметрами и доказательством.

/- 2. smaller_special_factor
Дано:
  {n : ℕ} (h : n%4=3) (hn : ¬ n.Prime)
Докажи:
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p<n ∧ p%4=3

-/
-- Моё прочтение:
-- Здесь напиши theorem smaller_special_factor с собственными параметрами и доказательством.

/- 3. special_prime_after_gap
Дано:
  (n gap : ℕ)
Докажи:
  ∃ p : ℕ, n+gap<p ∧ p.Prime ∧ p%4=3

-/
-- Моё прочтение:
-- Здесь напиши theorem special_prime_after_gap с собственными параметрами и доказательством.

/- 4. special_prime_outside
Дано:
  (s : Finset ℕ)
Докажи:
  ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p∉s
Синтез: повтори №76 escape_finset с дополнительным свойством.
-/
-- Моё прочтение:
-- Здесь напиши theorem special_prime_outside с собственными параметрами и доказательством.

/- Проверка по памяти: Зачем удаляется 3 из произведения? Почему один из двух множителей обязан иметь остаток 3? -/

end DrillLean.NumberTheory.Lesson77
