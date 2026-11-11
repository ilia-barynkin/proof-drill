import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.Discrete.Lesson80

/-!
Урок 80. Конечные конструкции и индукция по набору

Цель: связать конструкции Finset с их спецификациями и индукцией.
Предпосылки: №79; BigOperators, неравенства и произведения.
s.powerset перечисляет подмножества; s.biUnion f объединяет конечное семейство.
min/max могут вернуть дополнительное верхнее/нижнее значение; min'/max'
требуют h:s.Nonempty и возвращают элемент исходного упорядоченного типа.
Classical.choose h выбирает свидетель, choose_spec h доказывает принадлежность.

Источник: Mathematics in Lean, разделы 6.1.
Разбор и рисунки: README.md; точные леммы: Cheatsheet.md.
Прочитай примеры, затем сам напиши сигнатуры theorem и доказательства.
-/

#check Finset.induction_on
#check Finset.prod_insert
#check Finset.mem_powerset
#check Finset.mem_biUnion
#check Finset.min
#check Finset.min'
#check Finset.max
#check Finset.max'
#check Finset.inf
#check Finset.sup
#check Finset.fold
#check Finset.mem_toList

example (s t : Finset ℕ) : t ∈ s.powerset ↔ t ⊆ s := Finset.mem_powerset
example (s : Finset ℕ) (h : s.Nonempty) : Classical.choose h ∈ s :=
  Classical.choose_spec h
example : (Finset.range 4).fold (fun x y : ℕ => x+y) 0 (fun i => i^2) = 14 := by decide
-- fold требует ассоциативности и коммутативности; сумма не зависит от порядка.

/- 1. nonzero_product
Дано:
  {α : Type*} [DecidableEq α] (s : Finset α) (f : α→ℕ) (h : ∀ x∈s, f x ≠ 0)
Докажи:
  (∏ x∈s, f x) ≠ 0
Докажи через Finset.induction_on.
-/
-- Моё прочтение:
-- Здесь напиши theorem nonzero_product с собственными параметрами и доказательством.

/- 2. minimum_is_lower
Дано:
  (s : Finset ℕ) (h : s.Nonempty) {x : ℕ} (hx : x∈s)
Докажи:
  s.min' h ≤ x

-/
-- Моё прочтение:
-- Здесь напиши theorem minimum_is_lower с собственными параметрами и доказательством.

/- 3. union_witness
Дано:
  {α β : Type*} [DecidableEq β] (s : Finset α) (f : α→Finset β) (y : β)
Докажи:
  y∈s.biUnion f ↔ ∃ x∈s, y∈f x

-/
-- Моё прочтение:
-- Здесь напиши theorem union_witness с собственными параметрами и доказательством.

/- 4. finite_bound
Дано:
  (s : Finset ℕ)
Докажи:
  ∃ n : ℕ, ∀ x∈s, x<n
Синтез: переход от конечности к численной границе; повторение №76.
-/
-- Моё прочтение:
-- Здесь напиши theorem finite_bound с собственными параметрами и доказательством.

/- Проверка по памяти: Почему нужен ha:a∉s в шаге insert? Что можно выбрать из пустого набора? -/

end DrillLean.Discrete.Lesson80
