import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson50

variable {α β γ I : Type*}

/-!
Урок 50. Множество значений и ограничения

Цель: отличать глобальное свойство функции от свойства на выбранном множестве.
Перед началом: №44–48.

Для f : α → β множество Set.range f : Set β состоит из всех значений функции.
По определению y ∈ range f означает ∃ x, f x = y. В отличие от образа
f '' s, здесь нет условия x ∈ s: допускается любой аргумент из α.
Сам range f — множество, а утверждение range f = univ говорит,
что оно содержит каждое значение типа β.

Некоторые свойства задаются только на выбранном множестве s : Set α.
Set.InjOn f s требует: для x, y из s равенство f x = f y влечёт x = y.
Для применения такого доказательства нужны принадлежности обоих аргументов s.
Глобальная инъективность Function.Injective f этих предпосылок не требует.

Set.MapsTo f s u означает, что каждый элемент s отображается в u:
∀ ⦃x⦄, x ∈ s → f x ∈ u. Это свойство функции относительно двух множеств.
По определению прообраза оно совпадает с условием s ⊆ f ⁻¹' u.
Поэтому теоремы, ожидающие такое включение, могут принять доказательство MapsTo.
В последнем примере отдельно показано, как условие на знак позволяет раскрыть модуль.

В комментариях знак ⊢ обозначает текущую цель — то, что ещё нужно доказать.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/
-- #check показывает тип объявления; эта команда не доказывает цель.
-- Set.mem_range даёт y ∈ range f ↔ ∃ x, f x = y.
-- Требуются свидетель x и равенство его значения с y.
#check' Set.mem_range
-- Set.range_eq_univ : range f = univ ↔ Surjective f.
-- Равенство множества всех значений всему типу равносильно сюръективности.
#check' Set.range_eq_univ
-- Set.range_comp g f доказывает range (g ∘ f) = g '' range f.
-- Сначала f выбирает свои значения, затем g применяется к ним.
#check' Set.range_comp
-- Set.InjOn — определение со смыслом
-- ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → f x = f y → x = y.
-- Неявные x и y восстанавливаются по принадлежностям и равенству.
#check' Set.InjOn
-- Set.MapsTo принимает f, s и u и возвращает утверждение
-- ∀ ⦃x⦄, x ∈ s → f x ∈ u. Доказательство переносит принадлежность аргумента.
#check' Set.MapsTo

-- Нужно показать, что конкретное значение f x входит во множество всех значений.
example (f : α → β) (x : α) : f x ∈ range f := by
  -- Цель по определению требует ∃ y, f y = f x. Выбираем свидетель y := x;
  -- оставшееся равенство f x = f x подтверждается rfl.
  exact ⟨x, rfl⟩

-- h гарантирует, что значения на всех аргументах из s принадлежат u.
example (f : α → β) (s : Set α) (u : Set β) (h : MapsTo f s u) : f '' s ⊆ u := by
  -- Правая сторона image_subset_iff — s ⊆ f ⁻¹' u —
  -- после раскрытия определений совпадает с типом h. Направление .mpr
  -- возвращает нужное включение f '' s ⊆ u.
  exact Set.image_subset_iff.mpr h

-- Дана глобальная инъективность; требуется её ограничение на s.
example (f : α → β) (hf : Injective f) (s : Set α) : InjOn f s := by
  -- По определению InjOn вводим x, его принадлежность s, затем y,
  -- его принадлежность s и hxy : f x = f y. Двум принадлежностям
  -- не даём имён: глобальное hf работает без этих условий. Цель — x = y.
  intro x _ y _ hxy
  -- hf принимает равенство значений hxy и выдаёт равенство аргументов x = y.
  exact hf hxy

-- Дано целое x вместе с подтверждением неотрицательности.
example (x : ℤ) (hx : 0 ≤ x) : |x| = x := by
  -- abs_of_nonneg требует именно 0 ≤ x; hx подтверждает условие,
  -- поэтому результатом служит требуемое равенство |x| = x.
  exact abs_of_nonneg hx


/- 1. range_full_iff

Дано:
  (f : α → β)
Докажи:
  range f = univ ↔ Surjective f
После доказательства через свидетелей повтори одной леммой.
-/
-- Моё прочтение: Если область значений функции содержит каждое возможное значение функции, функция сюръективна.
-- Здесь напиши theorem range_full_iff с собственными параметрами и доказательством.

theorem range_full_iff
  (f : α -> β) :
  range f = univ <-> Surjective f := by
  unfold range
  unfold univ
  unfold Surjective
  simp only [ofPred]
  constructor
  intro h
  intro b
  apply congrFun at h
  specialize h b
  rw [h]
  simp only
  intro h
  simp only [h]
  rfl

theorem range_full_iff_short
  (f : α -> β) :
  range f = univ <-> Surjective f := by
  exact range_eq_univ

/- 2. range_composite

Дано:
  (f : α → β) (g : β → γ)
Докажи:
  range (g ∘ f) = g '' range f

-/
-- Моё прочтение:
-- Здесь напиши theorem range_composite с собственными параметрами и доказательством.

theorem range_composite
  (f : α -> β)
  (g : β -> γ) :
  range (g ∘ f) = g '' range f := by
  simp only [range_comp]

/- 3. abs_injective_on_nonnegative

Дано:
  Дополнительных параметров нет.
Докажи:
  InjOn (fun n : ℤ => |n|) {n | 0 ≤ n}

-/
-- Моё прочтение: для целых чисел положительных чисел равенство модулей равно равенству значений под модулем.
-- Здесь напиши theorem abs_injective_on_nonnegative с собственными параметрами и доказательством.

theorem abs_injective_on_nonnegative :
  InjOn (fun n : ℤ => |n|) {n | 0 ≤ n} := by
  simp only [Set.InjOn]
  intro x1 hx1 x2 hx2 h
  simp only [mem_ofPred] at *
  rw [abs_of_nonneg hx1, abs_of_nonneg hx2] at h
  exact h


/- 4. restrict_injectivity

Дано:
  (f : α → β) (s t : Set α) (hst : s ⊆ t) (hf : InjOn f t)
Докажи:
  InjOn f s
Повторение направления включения при ограничении универсального свойства.
-/
-- Моё прочтение: Из инъективности функции на множестве следует ее инъективность на ее подмножествах.
-- Здесь напиши theorem restrict_injectivity с собственными параметрами и доказательством.

theorem restrict_injectivity
  (f : α -> β)
  (s t : Set α)
  (hst : s ⊆ t)
  (hf : InjOn f t) :
  InjOn f s := by
  unfold InjOn at *
  intro x1 hx1 x2 hx2 h
  simp only [subset_def] at hst
  have hst1 := hst x1 hx1
  have hst2 := hst x2 hx2
  exact @hf x1 hst1 x2 hst2 h


/- Проверка по памяти (закрой опорные имена и примеры).
1. Чем различаются mem_image и mem_range? mem_image разбирает множества, mem_range - просто элементы
2. Можно ли из InjOn f s получить Injective f без условий на s? если s не включает или не равно образу f, то нет
3. Вспомни связь сюръективности и range. Сюръективность эквивалентна покрытию области значений всех возможных значений f
-/

end DrillLean.Functions.Lesson50
