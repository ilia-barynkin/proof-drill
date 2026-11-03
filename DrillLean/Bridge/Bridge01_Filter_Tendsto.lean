import Mathlib

open Filter
open scoped Topology

set_option autoImplicit false

namespace BridgeFilters

/-!
  BRIDGE 01 — Filter, Tendsto, Eventually, congr'

  Это дополнительный урок-инструментарий, а не Lesson28.
  Цель: понимать, КАКОЕ утверждение лежит перед тобой,
  прежде чем выбирать тактику.

  КАРТА:

      ℕ  ---u--->  ℝ
      atTop        𝓝 L

  Tendsto u atTop (𝓝 L) означает: u n стремится к L при n → ∞.

  Здесь два фильтра:
  * atTop : Filter ℕ — «для всех достаточно больших n»;
  * 𝓝 L  : Filter ℝ — «в любой окрестности L».

  Filter — не последовательность и не значение L.
  Это обобщённый способ описать, ГДЕ находится переменная
  при предельном переходе.

  Выражение
      ∀ᶠ n in atTop, P n
  означает
      ∃ N : ℕ, ∀ n ≥ N, P n.

  Есть и другие фильтры: например, 𝓝 a — окрестности
  точки a, а atTop для действительных чисел — уход x → +∞.

  ВАЖНО: у Tendsto три аргумента: функция, входной фильтр,
  выходной фильтр. Его не нужно «распаковывать» как ∃.

  Терминология:
  * eventually — свойство на хвосте / в некоторой окрестности;
  * congr  — замена по равенству в каждой точке;
  * congr' — замена по равенству лишь EVENTUALLY.

  Все примеры ниже имеют готовое доказательство.
  В упражнениях сигнатуры и доказательства пишешь сам.
-/

-- Посмотреть точные типы в собственной версии mathlib:
#check Filter.eventually_atTop
#check Filter.Tendsto.congr'
#check Filter.Tendsto.comp

/- ПРИМЕР 1. Перевод порога N в Eventually и обратно. -/
example (u : ℕ → ℝ) (N : ℕ)
    (h : ∀ n ≥ N, 0 ≤ u n) :
    ∀ᶠ n in atTop, 0 ≤ u n := by
  exact Filter.eventually_atTop.mpr ⟨N, h⟩

example (u : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, u n ≤ 10) :
    ∃ N : ℕ, ∀ n ≥ N, u n ≤ 10 := by
  exact Filter.eventually_atTop.mp h

/- ПРИМЕР 2. Два условия на хвосте без ручного max Nu Nv.
   filter_upwards собирает их на одном общем хвосте.
-/
example (u : ℕ → ℝ)
    (h₁ : ∀ᶠ n in atTop, 0 ≤ u n)
    (h₂ : ∀ᶠ n in atTop, u n ≤ 1) :
    ∀ᶠ n in atTop, 0 ≤ u n ∧ u n ≤ 1 := by
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  exact ⟨hn₁, hn₂⟩

/- ПРИМЕР 3. Предел не меняется от изменения конечного
   начального участка последовательности.

   u =ᶠ[atTop] v — сокращение для
       ∀у n in atTop, u n = v n.
   У congr' направление: из Tendsto u и u =ᶠ v
   получаем Tendsto v.
-/
example (u v : ℕ → ℝ) (L : ℝ)
    (hu : Tendsto u atTop (𝓝 L))
    (h : u =ᶠ[atTop] v) :
    Tendsto v atTop (𝓝 L) := by
  exact hu.congr' h

/- УПРАЖНЕНИЕ 1. eventual_band

   Пусть u : ℕ → ℝ и A B : ℝ.
   Известно:
     ∃ N : ℕ, ∀ n ≥ N, A ≤ u n
     ∃ M : ℕ, ∀ n ≥ M, u n ≤ B

   Докажи:
     ∀ᶠ n in atTop, A ≤ u n ∧ u n ≤ B

   Инструменты: eventually_atTop, filter_upwards.
   Не нужно искать общий max вручную.
-/

example
  (u : ℕ -> ℝ)
  (A B : ℝ)
  (hN : ∃ N : ℕ , ∀ n ≥ N, A ≤ u n)
  (hM : ∃ M : ℕ, ∀ n ≥ M, u n ≤ B):
  (∀ᶠ n in atTop, A ≤ u n ∧ u n ≤ B) := by
    apply Filter.eventually_atTop.mpr at hN
    apply Filter.eventually_atTop.mpr at hM
    filter_upwards [hN, hM] with n hn hm
    exact ⟨hn, hm⟩


/- УПРАЖНЕНИЕ 2. same_limit_after_tail

   Пусть u v : ℕ → ℝ, L : ℝ.
   Известно:
     Tendsto u atTop (𝓝 L)
     ∃ N : ℕ, ∀ n ≥ N, u n = v n

   Докажи:
     Tendsto v atTop (𝓝 L)

   Переиспользуй EventuallyEq и congr'.
-/

theorem same_limit_after_tail
  (u v : ℕ -> ℝ)
  (L : ℝ)
  (h : Tendsto u atTop (𝓝 L))
  (hN: ∃ N: ℕ, ∀ n ≥ N, u n = v n):
  Tendsto v atTop (𝓝 L) := by
  rw [<-Filter.eventually_atTop] at hN
  exact h.congr' hN

/- УПРАЖНЕНИЕ 3. finite_prefix_ignored

   Пусть u : ℕ → ℝ, L c : ℝ, N : ℕ.
   Известно:
     Tendsto u atTop (𝓝 L)

   Докажи:
     Tendsto
       (fun n : ℕ => if n < N then c else u n)
       atTop (𝓝 L)

   Идея: на хвосте n ≥ N две последовательности совпадают.
   Для преобразования n ≥ N в ¬ n < N можно использовать omega.
   Если цель включает if, можно разделить случаи или упростить
   ветвление, имея соответствующее неравенство.
-/

theorem finite_prefix_ignored
  (u : ℕ -> ℝ)
  (N : ℕ)
  (L c : ℝ)
  (h: Tendsto u atTop (𝓝 L)) :
  Tendsto (fun n : ℕ => if n < N then c else u n)
    atTop (𝓝 L) := by
  apply h.congr'
  apply Filter.eventually_atTop.mpr
  use N
  intro n hn
  dsimp only
  split
  · rename_i hN
    absurd hn
    linarith
  · rename_i hN
    rfl






end BridgeFilters
