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
#check Set.mem_sdiff
#check Set.mem_compl_iff
#check Set.sdiff_eq
#check Set.compl_union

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
-- Моё прочтение:
-- Здесь напиши theorem diff_inside с собственными параметрами и доказательством.

/- 2. subtract_larger

Дано:
  (s t u : Set α) (h : t ⊆ u)
Докажи:
  s \ u ⊆ s \ t

-/
-- Моё прочтение:
-- Здесь напиши theorem subtract_larger с собственными параметрами и доказательством.

/- 3. difference_disjoint

Дано:
  (s t : Set α)
Докажи:
  (s \ t) ∩ t = ∅

-/
-- Моё прочтение:
-- Здесь напиши theorem difference_disjoint с собственными параметрами и доказательством.

/- 4. diff_inter_split

Дано:
  (s t u : Set α)
Докажи:
  s \ (t ∩ u) = (s \ t) ∪ (s \ u)

-/
-- Моё прочтение:
-- Здесь напиши theorem diff_inter_split с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Как построить и как разобрать x ∈ s \ t?
2. При увеличении вычитаемого множества разность растёт или уменьшается?
3. В какой части №4 может потребоваться classical?
-/

end DrillLean.Sets.Lesson37
