import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson47

variable {α β γ I : Type*}

/-!
Урок 47. Образ и свидетели

Цель: строить и разбирать принадлежность образу, сохраняя направление равенства.
Перед началом: №46 и Sets №36, 38.

Пусть f : α → β, а s : Set α — множество аргументов. Образ f '' s : Set β
содержит значения f на элементах s; в обозначении стоят два апострофа.
По определению y ∈ f '' s раскрывается в ∃ x, x ∈ s ∧ f x = y.
Значение y уже задано, а подходящий аргумент x нужно найти или извлечь
из доказательства принадлежности образу.

Для построения такой принадлежности нужны три объекта: свидетель x : α,
доказательство hx : x ∈ s и доказательство hxy : f x = y.
Запись ⟨x, hx, hxy⟩ сокращает ⟨x, ⟨hx, hxy⟩⟩: внешние скобки строят
существование, внутренние — конъюнкцию двух условий о выбранном x.

При разборе существующего доказательства тот же рисунок скобок служит
шаблоном извлечения. В rcases или rintro на месте равенства можно написать
rfl: тогда y подставляется как f x в оставшуюся цель. Это использование
полученного равенства, а не предположение, что исходное y было записано так.
Включение образов доказывается для произвольного значения y, а не для
произвольно выбранного заранее аргумента x.

В комментариях знак ⊢ обозначает текущую цель — то, что ещё нужно доказать.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/
-- #check показывает тип объявления; эта команда не доказывает цель.
-- Set.mem_image f s y : y ∈ f '' s ↔ ∃ x ∈ s, f x = y.
-- Функция, множество и проверяемое значение — явные аргументы теоремы.
#check' Set.mem_image

-- Set.mem_image_of_mem принимает функцию f и hx : x ∈ s,
-- после чего даёт f x ∈ f '' s. Равенство f x = f x обеспечено выбранным значением.
#check' Set.mem_image_of_mem

-- Set.image_mono принимает h : s ⊆ t и даёт f '' s ⊆ f '' t.
-- Включение переносится на образы при одной и той же функции.
#check' Set.image_mono

-- Set.image_union f s t доказывает f '' (s ∪ t) = (f '' s) ∪ (f '' t).
#check' Set.image_union

-- Set.image_comp g f s для f : α → β и g : β → γ
-- доказывает (g ∘ f) '' s = g '' (f '' s). Порядок явных функций — g, затем f.
#check' Set.image_comp

-- Даны x и hx : x ∈ s. Цель требует существование аргумента
-- из s, значение которого равно f x.
example (f : α → β) (s : Set α) (x : α) (hx : x ∈ s) : f x ∈ f '' s := by

  -- Выбираем свидетель x. Принадлежность s подтверждает hx,
  -- а равенство f x = f x доказывается rfl. Скобки собирают существование
  -- с двумя условиями, то есть принадлежность f x образу.
  exact ⟨x, hx, rfl⟩

-- Повторяем ту же цель через готовую теорему вместо явного построения ∃.
example (f : α → β) (s : Set α) (x : α) (hx : x ∈ s) : f x ∈ f '' s := by

  -- f указывает, какую функцию применить, hx подтверждает принадлежность
  -- её аргумента s. Заключение теоремы — ровно f x ∈ f '' s.
  exact Set.mem_image_of_mem f hx

-- Дано включение h : s ⊆ t. Требуется перенос принадлежности между образами.
example (f : α → β) (s t : Set α) (h : s ⊆ t) : f '' s ⊆ f '' t := by

  -- Вводим произвольное y и разбираем доказательство y ∈ f '' s.
  -- Получаем x, hx : x ∈ s и f x = y; шаблон rfl подставляет f x вместо y.
  -- Теперь цель: ⊢ f x ∈ f '' t.
  rintro y ⟨x, hx, rfl⟩

  -- Сохраняем свидетель x. Включение h принимает hx и даёт h hx : x ∈ t.
  -- Равенство значения с f x рефлексивно, поэтому эти данные строят нужный образ.
  exact ⟨x, h hx, rfl⟩

/- 1. image_of_singleton

Дано:
  (f : α → β) (a : α)
Докажи:
  f '' {a} = {f a}
Повторение singleton и равенства множеств.
-/
-- Моё прочтение: образ множества из одного элемента равен множеству, где валяется f a
-- Здесь напиши theorem image_of_singleton с собственными параметрами и доказательством.

theorem image_of_singleton
  (f : α -> β)
  (a : α) :
  f '' {a} = {f a} := by
  simp only [image]
  ext x
  simp only [mem_ofPred]
  constructor
  rintro ⟨a_1, ⟨hl, hr⟩⟩
  simp only [mem_singleton_iff] at hl
  rw [hl] at hr
  simp [mem_singleton_iff]
  rw [hr]
  intro h
  apply Exists.intro a
  simp [mem_singleton_iff] at *
  rw [h]

/- 2. image_of_union

Дано:
  (f : α → β) (s t : Set α)
Докажи:
  f '' (s ∪ t) = (f '' s) ∪ (f '' t)
Сначала через свидетелей и ext, затем через одну лемму.
-/
-- Моё прочтение: образ объединения множества равен объединению прообразов
-- Здесь напиши theorem image_of_union с собственными параметрами и доказательством.

theorem image_of_union
  (f : α -> β)
  (s t : Set α) :
  f '' (s ∪ t) = (f '' s) ∪ (f '' t) := by
  simp only [image]
  ext x
  constructor
  intro h
  simp only [mem_ofPred_eq] at *
  simp only [mem_union, mem_ofPred_eq]
  obtain ⟨a, ⟨hl, hr⟩⟩ := h
  simp only [mem_union] at hl
  obtain (hll | hlr) := hl
  have : ∃ a ∈ s, f a = x := by
    apply Exists.intro a
    simp only [hll, hr]
    trivial
  simp only [this]
  simp only [true_or]
  have : ∃ a ∈ t, f a = x := by
    apply Exists.intro a
    simp only [hlr, hr]
    trivial
  simp only [this]
  simp only [or_true]
  simp only [mem_union, mem_ofPred_eq]
  rintro (⟨a, ⟨hll, hrr⟩⟩ | _)
  apply Exists.intro a
  simp only [hll, true_or, hrr]
  trivial
  rename_i h
  obtain ⟨a, ⟨hl, hr⟩⟩ := h
  use a
  simp only [hl, or_true, hr]
  trivial

theorem image_of_union_short
  (f : α -> β)
  (s t : Set α) :
  f '' (s ∪ t) = (f '' s) ∪ (f '' t) := by
  simp only [image_union]

/- 3. image_composite

Дано:
  (f : α → β) (g : β → γ) (s : Set α)
Докажи:
  (g ∘ f) '' s = g '' (f '' s)
Сравни порядок с прообразом композиции из №46.
-/
-- Моё прочтение: образ композиции равен композиции образов
-- Здесь напиши theorem image_composite с собственными параметрами и доказательством.

theorem image_composite
  (f : α -> β)
  (g : β -> γ)
  (s : Set α) :
  (g ∘ f) '' s = g '' (f '' s) := by
  simp only [image_comp]

/- 4. image_nonempty_iff

Дано:
  (f : α → β) (s : Set α)
Докажи:
  (f '' s).Nonempty ↔ s.Nonempty

-/
-- Моё прочтение: Образ множества не пустой титт, когда это множество не пустое.
-- Здесь напиши theorem image_nonempty_iff с собственными параметрами и доказательством.

theorem image_nonempty_iff
  (f : α -> β)
  (s : Set α) :
  (f '' s).Nonempty <-> s.Nonempty := by
  unfold Set.Nonempty at *
  constructor
  rintro ⟨x, h⟩
  simp only [image] at h
  simp only [mem_ofPred] at h
  obtain ⟨a, has, h⟩ := h
  use a
  rintro ⟨x, hx⟩
  simp only [mem_image]
  simp only [↓existsAndEq]
  use x

/- Проверка по памяти (закрой опорные имена и примеры).
1. В какую сторону направлено равенство в mem_image?
2. Воспроизведи mem_image_of_mem и image_mono.
3. Что делает rfl внутри шаблона rcases?
-/

end DrillLean.Functions.Lesson47
