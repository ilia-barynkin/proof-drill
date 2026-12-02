import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson51

variable {α β γ I : Type*}

/-!
Урок 51. Образы семейств и пустой индекс

Цель: переносить семейства через функции и замечать условие непустоты индексов.
Перед началом: Sets №39–41; Functions №47–50.

Пусть I — тип индексов. Семейство A : I → Set α сопоставляет индексу i
множество аргументов A i, а B : I → Set β — множество значений B i.
Операции ⋃ и ⋂ собирают соответственно принадлежность хотя бы одному
множеству семейства и принадлежность каждому из них.

Прообраз по f : α → β проверяет условия на одном значении f x,
поэтому сохраняет и индексированные объединения, и пересечения.
Образ сохраняет объединения; для пересечений без дополнительных условий
опорная теорема утверждает только включение. Доказательство этого включения
ниже сохраняет один аргумент x сразу для всех индексов.

В объявлении произвольного типа I не предполагается, что у него есть элемент.
PEmpty — конкретный пустой тип: аргумент i : PEmpty невозможно предъявить.
Поэтому «для каждого i : PEmpty выполнено условие» истинно независимо
от условия: нет индекса, для которого его пришлось бы проверять.
При работе с ∃ это рассуждение неприменимо, поскольку существование
требует предъявить индекс. Последний пример отдельно проверяет поведение ⋂.

В комментариях знак ⊢ обозначает текущую цель — то, что ещё нужно доказать.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/
-- #check показывает тип объявления; эта команда не доказывает цель.
-- Set.preimage_iUnion выражает f ⁻¹' (⋃ i, B i) = ⋃ i, f ⁻¹' B i.
-- Обе стороны — множества элементов α; индексы остаются теми же.
#check' Set.preimage_iUnion
-- Set.preimage_iInter выражает f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i.
-- Дополнительного условия на наличие индекса здесь нет.
#check' Set.preimage_iInter
-- Set.image_iUnion выражает f '' (⋃ i, A i) = ⋃ i, f '' A i.
#check' Set.image_iUnion
-- Set.image_iInter_subset принимает семейство A и функцию f
-- и даёт f '' (⋂ i, A i) ⊆ ⋂ i, f '' A i. Это включение, а не равенство.
#check' Set.image_iInter_subset

-- Даны f и семейство множеств результатов B. Цель — закон прообраза пересечения.
example (f : α → β) (B : I → Set β) :
    f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i := by
  -- Теорема уже имеет вид требуемого равенства. Lean выводит
  -- неявные f и B из цели; новых предпосылок у неё нет.
  exact Set.preimage_iInter

-- Во втором примере нужно получить принадлежность каждому образу
-- из принадлежности образу всего пересечения.
example (A : I → Set α) (f : α → β) :
    f '' (⋂ i, A i) ⊆ ⋂ i, f '' A i := by
  -- Вводим y и разбираем доказательство его принадлежности образу.
  -- Получаем x с hx : x ∈ ⋂ i, A i и подставляем f x вместо y.
  -- Теперь цель: ⊢ f x ∈ ⋂ i, f '' A i.
  rintro y ⟨x, hx, rfl⟩
  -- Направление .mpr получает принадлежность пересечению из утверждения
  -- обо всех индексах. Остаётся цель ∀ i, f x ∈ f '' A i.
  apply Set.mem_iInter.mpr
  -- Рассматриваем произвольный i : I; теперь нужно f x ∈ f '' A i.
  intro i
  -- Выбираем для образа тот же свидетель x. Из hx теорема mem_iInter.mp
  -- даёт ∀ i, x ∈ A i, а её применение к текущему i — x ∈ A i.
  -- Последний компонент rfl доказывает f x = f x.
  exact ⟨x, Set.mem_iInter.mp hx i, rfl⟩

-- Теперь тип индексов пуст. Требуется равенство пересечения всему множеству элементов.
example (A : PEmpty → Set α) : (⋂ i, A i) = univ := by
  -- Вводим произвольный x : α; цель — x ∈ (⋂ i, A i) ↔ x ∈ univ.
  ext x
  -- simp раскрывает принадлежность пересечению как ∀ i : PEmpty, x ∈ A i.
  -- Утверждение по пустому типу истинно; принадлежность univ тоже истинна.
  -- Упрощение подтверждает эквивалентность двух истинных условий.
  simp


/- 1. preimage_union_family

Дано:
  (f : α → β) (B : I → Set β)
Докажи:
  f ⁻¹' (⋃ i, B i) = ⋃ i, f ⁻¹' B i
Повторение №39: сначала через принадлежность, затем через библиотечное имя.
-/
-- Моё прочтение: прообраз сохраняет объединение семейства
-- Здесь напиши theorem preimage_union_family с собственными параметрами и доказательством.

theorem preimage_union_family
  (f : α -> β)
  (B : I -> Set β) :
  f ⁻¹' (⋃ i, B i) = ⋃ i, f ⁻¹' B i := by
  ext x
  simp only [mem_iUnion]
  constructor
  intro ⟨b, h⟩
  simp only [mem_range] at h
  obtain ⟨⟨i, hl⟩, hr⟩ := h
  apply Exists.intro i
  unfold preimage
  simp only [mem_ofPred]
  rw [hl.symm] at hr
  exact hr
  rintro ⟨i, h⟩
  unfold preimage at *
  simp only [mem_ofPred] at *
  simp only [mem_iUnion]
  apply Exists.intro i
  exact h

theorem preimage_union_family_short
  (f : α -> β)
  (B : I -> Set β) :
  f ⁻¹' (⋃ i, B i) = ⋃ i, f ⁻¹' B i := by
  exact preimage_iUnion

/- 2. preimage_inter_family

Дано:
  (f : α → β) (B : I → Set β)
Докажи:
  f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i
Закрой пример и воспроизведи доказательство через mem_iInter.
-/
-- Моё прочтение: прообраз сохраняет пересечение семейства
-- Здесь напиши theorem preimage_inter_family с собственными параметрами и доказательством.

theorem preimage_inter_family
  (f : α -> β)
  (B : I -> Set β) :
  f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i := by
  ext x
  simp only [mem_preimage, mem_iInter]

theorem preimage_inter_family_short
  (f : α -> β)
  (B : I -> Set β) :
  f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i := by
  exact preimage_iInter

/- 3. image_union_family

Дано:
  (f : α → β) (A : I → Set α)
Докажи:
  f '' (⋃ i, A i) = ⋃ i, f '' A i

-/
-- Моё прочтение: образ сохраняет объединение семейства
-- Здесь напиши theorem image_union_family с собственными параметрами и доказательством.

theorem image_union_family
  (f : α -> β)
  (A : I -> Set α) :
  f '' (⋃ i, A i) = ⋃ i, f '' A i := by
  ext b
  simp only [mem_iUnion, mem_image]
  constructor
  rintro ⟨a, ⟨⟨i, hl⟩, hr⟩⟩
  apply Exists.intro i
  apply Exists.intro a
  simp only [hl, hr, true_and]
  rintro ⟨i, ⟨a, ⟨hl, hr⟩⟩⟩
  use a
  simp only [hr, and_true]
  use i

/- 4. injective_image_inter_family

Дано:
  (f : α → β) (A : I → Set α) (i₀ : I) (hf : Injective f)
Докажи:
  f '' (⋂ i, A i) = ⋂ i, f '' A i

-/
-- Моё прочтение: образ инъективной функции сохраняет пересечение семейства
-- Здесь напиши theorem injective_image_inter_family с собственными параметрами и доказательством.
theorem injective_image_inter_family
  (f : α → β)
  (A : I → Set α)
  (i₀ : I)
  (hf : Injective f) :
  f '' (⋂ i, A i) = ⋂ i, f '' A i := by
  ext x
  simp only [mem_image, mem_iInter]
  unfold Injective at *
  constructor
  rintro ⟨a, ⟨hl, hr⟩⟩
  intro i
  specialize hl i
  use a
  intro h
  have h₀ := h i₀
  --specialize h i₀
  obtain ⟨a0, ⟨hl0, hr0⟩⟩ := h₀
  use a0
  simp only [hr0, and_true]
  intro i
  replace h := h i
  obtain ⟨a, ⟨hl, hr⟩⟩ := h
  simp only [hr.symm] at hr0
  specialize @hf a0 a hr0
  simp only [hf.symm] at hl
  exact hl



/- 5. empty_index_counterexample

Дано:
  Дополнительных параметров нет.
Докажи:
  let f : Unit → Bool := fun _ => false;
  let A : PEmpty → Set Unit := fun _ => univ;
  f '' (⋂ i, A i) ≠ ⋂ i, f '' A i
Здесь f инъективна. Отдельно запиши, почему это так.
-/
-- Моё прочтение: идите нахуй
-- Здесь напиши theorem empty_index_counterexample с собственными параметрами и доказательством.

theorem unit_to_bool_injective
  (f : Unit → Bool) :
  Function.Injective f := by
  unfold Injective
  intro a₁ a₂ ha
  simp only

theorem empty_index_counterexample
  (f : Unit → Bool)
  (A : PEmpty → Set Unit) :
  f '' (⋂ i, A i) ≠ ⋂ i, f '' A i := by
  simp only [Set.iInter_of_empty]
  simp
  simp only [mem_range]







/- Проверка по памяти (закрой опорные имена и примеры).
1. Восстанови четыре закона семейства с условиями.
2. Почему бинарное пересечение не требует отдельного условия о числе индексов?
3. Что получится при пустом I, если f ещё и сюръективна?
-/

end DrillLean.Functions.Lesson51
