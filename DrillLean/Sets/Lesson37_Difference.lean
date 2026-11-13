import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Sets.Lesson37

variable {α β γ I : Type*}

/-!
Урок 37. Разность и дополнение

Цель: получать равенства с разностью из логики принадлежности.
Перед началом: №35–36.

x ∈ s \ t — пара x ∈ s и x ∉ t. Дополнение sᶜ берётся внутри типа α.
Из hnot : x ∉ t и hx : x ∈ t получаем hnot hx : False.
Если нужен разбор x ∈ s / x ∉ s без решающей процедуры, напиши classical,
затем by_cases hx : x ∈ s. classical не доказывает цель автоматически.
Ввод ∅: \empty; разность: два обратных слеша; ᶜ: \^c.
Основной результат — закон де Моргана для вычитания пересечения.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check' Set.mem_sdiff
#check' Set.mem_compl_iff
#check' Set.sdiff_eq
#check' Set.compl_union
-- mem_sdiff (x : α) : x ∈ s \ t ↔ x ∈ s ∧ x ∉ t
-- mem_compl_iff (s : Set α) (x : α) : x ∈ sᶜ ↔ x ∉ s
-- sdiff_eq (s t : Set α) : s \ t = s ∩ tᶜ
-- compl_union (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ
-- compl_inter_self (s : Set α) : sᶜ ∩ s = ∅

example (s t : Set α) (x : α) (hx : x ∈ s \ t) : x ∉ t := by
  exact hx.2

-- Новый приём: классический разбор принадлежности.
example (s : Set α) : s ∪ sᶜ = univ := by
  classical
  ext x
  constructor
  · intro _
    trivial
  · intro _
    by_cases hx : x ∈ s
    · exact Or.inl hx
    · exact Or.inr hx

/- 1. diff_inside

Дано:
  (s t : Set α)
Докажи:
  s \ t ⊆ s
Повторение включений.
-/
-- Моё прочтение: Разность первого и второго множества содержится в первом.
-- Здесь напиши theorem diff_inside с собственными параметрами и доказательством.
theorem diff_inside
  (s t : Set α):
  (s \ t ⊆ s) := by
    simp only [sdiff_eq]
    rintro x ⟨hxs, hxtc⟩
    exact hxs

/- 2. subtract_larger

Дано:
  (s t u : Set α) (h : t ⊆ u)
Докажи:
  s \ u ⊆ s \ t

-/
-- Моё прочтение:
-- Здесь напиши theorem subtract_larger с собственными параметрами и доказательством.

theorem subtract_larger
  (s t u : Set α)
  (h : t ⊆ u) :
  s \ u ⊆ s \ t := by
  intro x hx
  simp_all only [mem_sdiff, true_and]
  --rw [<-Set.mem_compl_iff]
  rw [subset_def] at h
  replace h := h x
  obtain ⟨l, r⟩ := hx
  by_contra! hc
  replace hc := h hc
  exact r hc

/- 3. difference_disjoint

Дано:
  (s t : Set α)
Докажи:
  (s \ t) ∩ t = ∅

-/
-- Моё прочтение: пересечение разности двух множеств с вычтенным равно пустому множеству.
-- Здесь напиши theorem difference_disjoint с собственными параметрами и доказательством.

theorem difference_disjoint
  (s t : Set α) :
  (s \ t) ∩ t = ∅ := by
  simp only [sdiff_eq]
  simp only [inter_assoc]
  simp only [compl_inter_self]
  exact inter_empty s

/- 4. diff_inter_split

Дано:
  (s t u : Set α)
Докажи:
  s \ (t ∩ u) = (s \ t) ∪ (s \ u)

-/

-- Моё прочтение: Разность пересечения равна объединению разностей
-- Здесь напиши theorem diff_inter_split с собственными параметрами и доказательством.

#check' inter_union_distrib_left
theorem diff_inter_split
  (s t u : Set α):
  (s \ (t ∩ u)) = (s \ t) ∪ (s \ u) := by
  simp only [sdiff_eq, compl_inter, inter_union_distrib_left]


/- Проверка по памяти (закрой опорные имена и примеры).
1. Как построить и как разобрать x ∈ s \ t?
2. При увеличении вычитаемого множества разность растёт или уменьшается?
    уменьшается
3. В какой части №4 может потребоваться classical?
    хз, я так и не понял что это такое
-/

end DrillLean.Sets.Lesson37
