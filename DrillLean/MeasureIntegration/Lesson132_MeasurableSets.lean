import Mathlib

set_option autoImplicit false

open Set Function Filter Topology MeasureTheory Asymptotics
open scoped Interval ENNReal

noncomputable section

namespace DrillLean.MeasureIntegration.Lesson132

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-!
Урок 132. Сигма-алгебра и измеримые отображения

Цель: построить измеримое множество из счётного семейства и прообразов.
Перед началом: множества, дополнение, счётные объединения и пересечения; прообраз функции.

MeasurableSpace α выбирает сигма-алгебру. MeasurableSet s — свойство
множества. Measurable f — измеримость функции: прообразы измеримых
множеств измеримы. Encodable ι даёт счётный тип индексов. Произвольное
несчётное объединение сигма-алгебра сохранять не обязана.
Не путай измеримость с непрерывностью: связь потребует BorelSpace.

Пояснения и рисунки: README.md. Имена и условия лемм: Cheatsheet.md.
В заданиях напиши своё прочтение, затем сигнатуру theorem и доказательство.
Все условия даны ниже; переменные из variable выше имеют указанные там типы
и классы. Решения предыдущих уроков не импортируются.
-/

#check MeasurableSet.compl
#check MeasurableSet.iUnion
#check MeasurableSet.iInter
#check MeasurableSet.preimage

example : MeasurableSet (∅ : Set α) := MeasurableSet.empty

example : MeasurableSet (univ : Set α) := MeasurableSet.univ

example : Measurable (fun x : α ↦ x) := measurable_id

/- 1. difference_measurable

Параметры и условия:
  {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
Цель:
  MeasurableSet (s \ t)

-/
-- Моё прочтение:
-- Здесь напиши theorem difference_measurable и доказательство.

/- 2. countable_union

Параметры и условия:
  {ι : Type*} [Encodable ι] {s : ι → Set α} (hs : ∀ i, MeasurableSet (s i))
Цель:
  MeasurableSet (⋃ i, s i)

-/
-- Моё прочтение:
-- Здесь напиши theorem countable_union и доказательство.

/- 3. countable_intersection

Параметры и условия:
  {ι : Type*} [Encodable ι] {s : ι → Set α} (hs : ∀ i, MeasurableSet (s i))
Цель:
  MeasurableSet (⋂ i, s i)

-/
-- Моё прочтение:
-- Здесь напиши theorem countable_intersection и доказательство.

/- 4. preimage_countable_union

Параметры и условия:
  {β : Type*} [MeasurableSpace β] (f : α → β) (hf : Measurable f) (s : ℕ → Set β) (hs : ∀ n, MeasurableSet (s n))
Цель:
  MeasurableSet (f ⁻¹' (⋃ n, s n))

-/
-- Моё прочтение:
-- Здесь напиши theorem preimage_countable_union и доказательство.

/- Проверка по памяти: закрой примеры и список имён.
Что именно выбирает MeasurableSpace?
Вспомни связь прообраза и объединения из курса Functions.
-/

end DrillLean.MeasureIntegration.Lesson132
