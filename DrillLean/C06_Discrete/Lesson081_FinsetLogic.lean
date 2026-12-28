import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.C06_Discrete.Lesson081

/-!
Урок 81. Finset: принадлежность, операции, отсутствие повторов

Цель: связать операции над конечными наборами с логикой принадлежности.
Предпосылки: множества Set, «и», «или», существование, равенство по элементам.

Finset α — тип конечных наборов элементов α без порядка и повторов.
Сам α при этом может быть бесконечным: например, Finset ℕ содержит лишь
конечное число натуральных элементов. Запись s.card возвращает число
различных элементов s, а h : x ∈ s доказывает принадлежность конкретного x.

Для операций, сравнивающих элементы, параметр [DecidableEq α] предоставляет
Lean решение равенства каждой пары элементов: доказательство равенства
либо неравенства. Для отбора по P : α → Prop аналогично нужен
[DecidablePred P], дающий решение P x для каждого x. Команда classical
может локально предоставить классические решения без вычислимого теста.

Равенство Finset доказывается совпадением принадлежности каждого элемента.
Повторы в записи набора исчезают. В образе s.image f повторы результатов
f тоже исчезают, поэтому разные исходные элементы могут уменьшить мощность
образа, если функция присылает их в одно значение.


Источник: Mathematics in Lean. Разбор и рисунки: README.md; опорные леммы: Cheatsheet.md.
В заданиях самостоятельно запиши сигнатуры theorem и доказательства.
-/

-- Из h : ∀ x, x ∈ s ↔ x ∈ t получает s = t.
-- Нужна эквивалентность для произвольного элемента, а не только одно включение.
#check' Finset.ext
-- x ∈ s ∩ t ↔ x ∈ s ∧ x ∈ t.
-- Принадлежность пересечению подтверждает сразу обе принадлежности.
#check' Finset.mem_inter
-- x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t.
-- Достаточно одной стороны; для использования данного «или» разбирают оба случая.
#check' Finset.mem_union
-- x ∈ s \ t ↔ x ∈ s ∧ x ∉ t.
-- В доказательстве разности нужны принадлежность первому набору и отсутствие во втором.
#check' Finset.mem_sdiff
-- x ∈ s.filter P ↔ x ∈ s ∧ P x.
-- Отбор сохраняет только элементы исходного s, удовлетворяющие P.
#check' Finset.mem_filter
-- y ∈ s.image f ↔ ∃ x ∈ s, f x = y.
-- Чтобы подтвердить принадлежность образу, нужны исходный x, его принадлежность
-- и равенство результата функции выбранному y.
#check' Finset.mem_image

-- Обе стороны содержат ровно 0, 1 и 2. Повтор единицы и порядок перечисления
-- не меняют Finset. decide вычисляет разрешимое равенство этих конкретных наборов
-- и превращает положительный результат проверки в доказательство.
example : ({0,1,1,2} : Finset ℕ) = {2,1,0} := by decide
-- Даны конечные наборы s и t; цель s∩t = t∩s. ext x вводит произвольный x
-- и меняет цель на эквивалентность принадлежностей. simp раскрывает mem_inter
-- с обеих сторон, а and_comm переставляет условия x∈s и x∈t.
example {α : Type*}
  [DecidableEq α]
  (s t : Finset α) :
  s∩t = t∩s := by
  ext x;
  simp [and_comm]
-- Функция отправляет оба элемента 0 и 1 в одно значение 0.
-- Поэтому образ содержит один элемент, и его card равна 1.
-- decide вычисляет образ и его мощность, затем подтверждает числовое равенство.
example : (({0,1} : Finset ℕ).image (fun _ => (0 : ℕ))).card = 1 := by decide
-- Без инъективности мощность образа может уменьшиться.

theorem finset_distribute
  {α : Type*}
  [DecidableEq α]
  (r s t : Finset α)
:
  r ∩ (s ∪ t) = (r ∩ s) ∪ (r ∩ t)
:= by
  ext x
  constructor
  intro hx
  rw [mem_inter, mem_union] at hx
  simp only [mem_union, mem_inter]
  obtain ⟨h, (hl | hr) ⟩ := hx
  constructor
  simp only [h, true_and, hl]
  simp only [h, true_and, hr, or_true]
  intro hx
  simp only [mem_inter, mem_union] at hx
  simp only [mem_union, mem_inter]
  obtain (⟨hxr, hxs⟩ | ⟨hxr , hxt⟩) := hx
  constructor
  exact hxr
  simp only [hxs, true_or]
  simp only [hxr, true_and, hxt, or_true]

--Сначала через принадлежность; затем найди именованную лемму.
theorem finset_distribute_short
  {α : Type*}
  [DecidableEq α]
  (r s t : Finset α)
:
  r ∩ (s ∪ t) = (r ∩ s) ∪ (r ∩ t)
:= by
  rw [Finset.inter_union_distrib_left]

theorem difference_twice
  {α : Type*}
  [DecidableEq α]
  (r s t : Finset α)
:
  (r \ s) \ t = r \ (s ∪ t)
:= by
  ext x
  simp only [mem_sdiff, mem_union, not_or]
  tauto

theorem filter_twice
  {α : Type*}
  (s : Finset α)
  (P Q : α → Prop)
  [DecidablePred P]
  [DecidablePred Q]
:
  (s.filter P).filter Q = s.filter (fun x => P x ∧ Q x)
:= by
  ext x
  rw [mem_filter, mem_filter, mem_filter]
  tauto


-- theorem compose_surjection_def
--   (f : α -> β)
--   (g : β -> γ)
--   (hf : Surjective f)
--   (hg : Surjective g) :
--   Surjective (g ∘ f) := by
--   unfold Surjective at *
--   intro x
--   specialize hg x
--   obtain ⟨b, hga⟩ := hg
--   specialize hf b
--   obtain ⟨a, hfa⟩ := hf
--   apply Exists.intro a
--   simp only [comp]
--   simp only [hfa]
--   exact hga


-- Повтори работу со свидетелями образа из C04_2_Functions.
theorem image_composition
  {α β γ : Type*}
  [DecidableEq β]
  [DecidableEq γ]
  (s : Finset α)
  (f : α→β)
  (g : β→γ)
:
  (s.image f).image g = s.image (g∘f)
:= by
  ext x
  rw [mem_image, mem_image]
  constructor
  intro ha
  obtain ⟨b, ha⟩ := ha
  rw [mem_image] at ha
  obtain ⟨⟨a, ⟨has, hfab⟩⟩, hbx⟩ := ha
  apply Exists.intro a
  simp [has]
  rw [hfab]
  exact hbx
  rintro ⟨a, ⟨has, hgfax⟩⟩
  simp at hgfax
  set b := f a with hb
  apply Exists.intro (b)
  simp only [mem_image]
  rw [hgfax]
  simp only [and_true]
  apply Exists.intro a
  simp only [has, true_and, hb.symm]


/- Проверка по памяти: Какой тип имеет s:Finset α и что означает x∈s? Что исчезает при превращении списка в Finset? -/

end DrillLean.C06_Discrete.Lesson081
