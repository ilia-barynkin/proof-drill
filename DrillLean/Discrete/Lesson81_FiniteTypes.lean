import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.Discrete.Lesson81

/-!
Урок 81. Fintype: конечный тип и правила подсчёта

Цель: различать конечный набор, конечный тип и тип элементов набора.
Предпосылки: №79–80; функции, произведение, дизъюнктное объединение α⊕β.
[Fintype α] даёт univ:Finset α и перечисление всех значений типа.
↥s — subtype {x // x∈s}; Lean автоматически снабжает его Fintype.
(i : I)→γ i — зависимое произведение, Σ i,γ i — зависимая сумма.
Пустые типы разрешены: сумма по пустому типу 0, произведение 1.

Источник: Mathematics in Lean, разделы 6.1, 6.2.
Разбор и рисунки: README.md; точные леммы: Cheatsheet.md.
Прочитай примеры, затем сам напиши сигнатуры theorem и доказательства.
-/

#check Fintype.card
#check Fintype.card_congr
#check Fintype.card_prod
#check Fintype.card_sum
#check Fintype.card_fun
#check Fintype.card_pi
#check Fintype.card_sigma
#check Fintype.card_coe

example {α : Type*} [Fintype α] (x : α) : x∈(Finset.univ : Finset α) := Finset.mem_univ x
example (s : Finset ℕ) : Fintype.card ↥s = s.card := by simp
example {I : Type*} [Fintype I] (γ : I→Type*) [∀ i, Fintype (γ i)] :
    Fintype.card (Σ i, γ i) = ∑ i, Fintype.card (γ i) := Fintype.card_sigma

/- 1. sum_times_product
Дано:
  {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
Докажи:
  Fintype.card ((α⊕β)×γ) = (Fintype.card α+Fintype.card β)*Fintype.card γ

-/
-- Моё прочтение:
-- Здесь напиши theorem sum_times_product с собственными параметрами и доказательством.

/- 2. word_count
Дано:
  (n k : ℕ)
Докажи:
  Fintype.card (Fin n→Fin k) = k^n
Длина n, алфавит из k символов; не добавляй k>0.
-/
-- Моё прочтение:
-- Здесь напиши theorem word_count с собственными параметрами и доказательством.

/- 3. dependent_choices
Дано:
  {I : Type*} [DecidableEq I] [Fintype I] (γ : I→Type*) [∀ i, Fintype (γ i)]
Докажи:
  Fintype.card ((i : I)→γ i) = ∏ i, Fintype.card (γ i)

-/
-- Моё прочтение:
-- Здесь напиши theorem dependent_choices с собственными параметрами и доказательством.

/- 4. count_by_equivalence
Дано:
  {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
Докажи:
  Fintype.card α = Fintype.card β
Сформулируй своими словами, какие четыре поля нужны для Equiv.
-/
-- Моё прочтение:
-- Здесь напиши theorem count_by_equivalence с собственными параметрами и доказательством.

/- Проверка по памяти: Сколько функций из пустого типа в пустой? Вспомни условия card_image: без инъективности мощность может упасть. -/

end DrillLean.Discrete.Lesson81
