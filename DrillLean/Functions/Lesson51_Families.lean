import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson51

variable {α β γ I : Type*}

/-!
Урок 51. Образы семейств и пустой индекс

Цель: переносить семейства через функции и замечать условие непустоты индексов.
Перед началом: Sets №39–41; Functions №47–50.

Прообраз сохраняет любые индексированные ⋃ и ⋂. Образ сохраняет ⋃.
Для равенства образа ⋂ при инъективной f дополнительно нужен индекс i₀ : I.
Если I пуст, ⋂ i, A i = univ; слева получится range f, справа — univ.
PEmpty — пустой тип; устранение невозможного i : PEmpty: cases i.
В этом уроке пять задач: последняя проверяет границу применимости результата.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check Set.preimage_iUnion
#check Set.preimage_iInter
#check Set.image_iUnion
#check Set.image_iInter_subset

example (f : α → β) (B : I → Set β) :
    f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i := by
  exact Set.preimage_iInter

example (A : I → Set α) (f : α → β) :
    f '' (⋂ i, A i) ⊆ ⋂ i, f '' A i := by
  rintro y ⟨x, hx, rfl⟩
  apply Set.mem_iInter.mpr
  intro i
  exact ⟨x, Set.mem_iInter.mp hx i, rfl⟩

example (A : PEmpty → Set α) : (⋂ i, A i) = univ := by
  ext x
  simp

/- 1. preimage_union_family

Дано:
  (f : α → β) (B : I → Set β)
Докажи:
  f ⁻¹' (⋃ i, B i) = ⋃ i, f ⁻¹' B i
Повторение №39: сначала через принадлежность, затем через библиотечное имя.
-/
-- Моё прочтение:
-- Здесь напиши theorem preimage_union_family с собственными параметрами и доказательством.

/- 2. preimage_inter_family

Дано:
  (f : α → β) (B : I → Set β)
Докажи:
  f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i
Закрой пример и воспроизведи доказательство через mem_iInter.
-/
-- Моё прочтение:
-- Здесь напиши theorem preimage_inter_family с собственными параметрами и доказательством.

/- 3. image_union_family

Дано:
  (f : α → β) (A : I → Set α)
Докажи:
  f '' (⋃ i, A i) = ⋃ i, f '' A i

-/
-- Моё прочтение:
-- Здесь напиши theorem image_union_family с собственными параметрами и доказательством.

/- 4. injective_image_inter_family

Дано:
  (f : α → β) (A : I → Set α) (i₀ : I) (hf : Injective f)
Докажи:
  f '' (⋂ i, A i) = ⋂ i, f '' A i

-/
-- Моё прочтение:
-- Здесь напиши theorem injective_image_inter_family с собственными параметрами и доказательством.

/- 5. empty_index_counterexample

Дано:
  Дополнительных параметров нет.
Докажи:
  let f : Unit → Bool := fun _ => false;
  let A : PEmpty → Set Unit := fun _ => univ;
  f '' (⋂ i, A i) ≠ ⋂ i, f '' A i
Здесь f инъективна. Отдельно запиши, почему это так.
-/
-- Моё прочтение:
-- Здесь напиши theorem empty_index_counterexample с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Восстанови четыре закона семейства с условиями.
2. Почему бинарное пересечение не требует отдельного условия о числе индексов?
3. Что получится при пустом I, если f ещё и сюръективна?
-/

end DrillLean.Functions.Lesson51
