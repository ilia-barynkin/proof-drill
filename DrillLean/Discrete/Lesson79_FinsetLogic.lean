import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.Discrete.Lesson79

/-!
Урок 79. Finset: принадлежность, операции, отсутствие повторов

Цель: переносить логику множеств на вычислимые конечные наборы.
Предпосылки: Set, ∧, ∨, ∃, ext; отдельный набор Finset α не делает α конечным.
[DecidableEq α] нужен операциям, сравнивающим элементы. filter требует
[DecidablePred P]. classical может поставить такие экземпляры для доказательства.
Finset не хранит порядок и кратность; List хранит оба.

Источник: Mathematics in Lean, разделы 6.1, 5.3 (мост).
Разбор и рисунки: README.md; точные леммы: Cheatsheet.md.
Прочитай примеры, затем сам напиши сигнатуры theorem и доказательства.
-/

#check Finset.ext
#check Finset.mem_inter
#check Finset.mem_union
#check Finset.mem_sdiff
#check Finset.mem_filter
#check Finset.mem_image

example : ({0,1,1,2} : Finset ℕ) = {2,1,0} := by decide
example {α : Type*} [DecidableEq α] (s t : Finset α) : s∩t = t∩s := by
  ext x; simp [and_comm]
example : (({0,1} : Finset ℕ).image (fun _ => (0 : ℕ))).card = 1 := by decide
-- Без инъективности мощность образа может уменьшиться.

/- 1. finset_distribute
Дано:
  {α : Type*} [DecidableEq α] (r s t : Finset α)
Докажи:
  r∩(s∪t) = (r∩s)∪(r∩t)
Сначала через принадлежность; затем найди именованную лемму.
-/
-- Моё прочтение:
-- Здесь напиши theorem finset_distribute с собственными параметрами и доказательством.

/- 2. difference_twice
Дано:
  {α : Type*} [DecidableEq α] (r s t : Finset α)
Докажи:
  (r \ s) \ t = r \ (s∪t)

-/
-- Моё прочтение:
-- Здесь напиши theorem difference_twice с собственными параметрами и доказательством.

/- 3. filter_twice
Дано:
  {α : Type*} (s : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
Докажи:
  (s.filter P).filter Q = s.filter (fun x => P x ∧ Q x)

-/
-- Моё прочтение:
-- Здесь напиши theorem filter_twice с собственными параметрами и доказательством.

/- 4. image_composition
Дано:
  {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α) (f : α→β) (g : β→γ)
Докажи:
  (s.image f).image g = s.image (g∘f)
Повтори работу со свидетелями образа из Functions.
-/
-- Моё прочтение:
-- Здесь напиши theorem image_composition с собственными параметрами и доказательством.

/- Проверка по памяти: Какой тип имеет s:Finset α и что означает x∈s? Что исчезает при превращении списка в Finset? -/

end DrillLean.Discrete.Lesson79
