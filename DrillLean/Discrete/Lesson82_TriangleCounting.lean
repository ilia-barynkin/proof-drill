import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.Discrete.Lesson82

/-!
Урок 82. Подсчёт треугольника по слоям

Цель: превратить рисунок решётчатых точек в равенство Finset и подсчёт.
Предпосылки: №79–81; sums, Set.InjOn, Disjoint. ∏ типов и ×ˢ наборов различаются.
triangle n содержит (i,j) с 0≤i<j≤n. weakTriangle n содержит 0≤i≤j<n.
Подготовленный row задаёт горизонтальный слой. Для card_biUnion требуется
попарная непересекаемость слоёв. Можно использовать ранее решённые задачи.
Сравнение трёх подходов — слои, эквивалентность, отражение — в README.

Источник: Mathematics in Lean, разделы 6.2.
Разбор и рисунки: README.md; точные леммы: Cheatsheet.md.
Прочитай примеры, затем сам напиши сигнатуры theorem и доказательства.
-/

#check Finset.card_product
#check Finset.card_union
#check Finset.card_union_of_disjoint
#check Finset.card_image_of_injective
#check Finset.card_image_of_injOn
#check Finset.card_biUnion
#check Finset.sum_range_id
#check Finset.card_bij

def triangle (n : ℕ) : Finset (ℕ×ℕ) :=
  {p∈Finset.range (n+1) ×ˢ Finset.range (n+1) | p.1<p.2}
def weakTriangle (n : ℕ) : Finset (ℕ×ℕ) :=
  {p∈Finset.range n ×ˢ Finset.range n | p.1≤p.2}
def row (j : ℕ) : Finset (ℕ×ℕ) := (Finset.range j).image (fun i => (i,j))
example (j : ℕ) : (row j).card = j := by
  rw [row, Finset.card_image_of_injective, Finset.card_range]
  intro a b h; exact (Prod.mk.inj h).1
example (j k : ℕ) (h : j≠k) : Disjoint (row j) (row k) := by
  simp [row, Finset.disjoint_iff_ne, h]

/- 1. translated_intervals
Дано:
  (m n : ℕ) (h : n ≤ m)
Докажи:
  (Finset.range n ∪ (Finset.range n).image (fun i => m+i)).card = 2*n
Повторение: инъективность сдвига и непересекаемость.
-/
-- Моё прочтение:
-- Здесь напиши theorem translated_intervals с собственными параметрами и доказательством.

/- 2. triangle_rows
Дано:
  (n : ℕ)
Докажи:
  triangle n = (Finset.range (n+1)).biUnion row

-/
-- Моё прочтение:
-- Здесь напиши theorem triangle_rows с собственными параметрами и доказательством.

/- 3. triangle_card
Дано:
  (n : ℕ)
Докажи:
  (triangle n).card = (n+1)*n/2
Синтез: слои и сумма. Можно использовать triangle_rows.
-/
-- Моё прочтение:
-- Здесь напиши theorem triangle_card с собственными параметрами и доказательством.

/- 4. weak_triangle_card
Дано:
  (n : ℕ)
Докажи:
  (weakTriangle n).card = (triangle n).card
Построй биекцию точек; сравни границы i≤j<n и i<j≤n.
-/
-- Моё прочтение:
-- Здесь напиши theorem weak_triangle_card с собственными параметрами и доказательством.

/- Проверка по памяти: Где нужны инъективность и непересекаемость? Проверь формулу на n=0; что считается при n=1? -/

end DrillLean.Discrete.Lesson82
