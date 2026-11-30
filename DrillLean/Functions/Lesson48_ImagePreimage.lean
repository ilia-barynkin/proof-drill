import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson48

variable {α β γ I : Type*}


/-!
Урок 48. Связь образа и прообраза

Цель: помнить безусловные включения и условия превращения их в равенства.
Перед началом: №44–47.

Для f : α → β образ переносит множество s : Set α к значениям,
а прообраз переносит u : Set β к аргументам. Утверждение f '' s ⊆ u
говорит, что все значения f на s лежат в u. То же требование можно записать
как s ⊆ f ⁻¹' u: каждый x из s удовлетворяет f x ∈ u.
Теорема Set.image_subset_iff связывает эти две формулировки эквивалентностью.

Последовательное применение образа и прообраза не всегда возвращает
исходное множество. При возвращении к аргументам могут добавиться другие
элементы с теми же значениями. При возвращении к значениям остаются только
значения, у которых есть прообраз. Поэтому без условий получаются включения
s ⊆ f ⁻¹' (f '' s) и f '' (f ⁻¹' u) ⊆ u.

Опорные теоремы отдельно указывают условия для равенств: инъективность
исключает разные аргументы с одинаковым значением, сюръективность обеспечивает
прообраз каждого значения. В примерах ниже разобраны безусловные включения
и выбор направления .mpr у уже доказанной эквивалентности.

В комментариях знак ⊢ обозначает текущую цель — то, что ещё нужно доказать.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/
-- #check показывает тип объявления; эта команда не доказывает цель.
-- Set.image_subset_iff : f '' s ⊆ u ↔ s ⊆ f ⁻¹' u.
-- Её .mp идёт слева направо, .mpr — от условия на аргументы к условию на образ.
#check' Set.image_subset_iff

-- Set.subset_preimage_image f s доказывает s ⊆ f ⁻¹' (f '' s).
-- Аргумент из s остаётся допустимым свидетелем своего значения.
#check' Set.subset_preimage_image

-- Set.image_preimage_subset f u доказывает f '' (f ⁻¹' u) ⊆ u.
-- Условие прообраза уже гарантирует принадлежность значения u.
#check' Set.image_preimage_subset

-- Set.preimage_image_eq принимает s и hf : Injective f
-- и даёт f ⁻¹' (f '' s) = s. Здесь условие относится к функции.
#check' Set.preimage_image_eq

-- Set.image_preimage_eq принимает u и hf : Surjective f
-- и даёт f '' (f ⁻¹' u) = u.
#check' Set.image_preimage_eq

-- h доказывает правую сторону эквивалентности image_subset_iff;
-- цель — её левая сторона.
example (f : α → β) (s : Set α) (u : Set β) (h : s ⊆ f ⁻¹' u) : f '' s ⊆ u := by

  -- Направление .mpr принимает h : s ⊆ f ⁻¹' u
  -- и возвращает доказательство требуемого f '' s ⊆ u.
  exact Set.image_subset_iff.mpr h

-- Нужно перенести произвольный элемент s в прообраз образа.
example (f : α → β) (s : Set α) : s ⊆ f ⁻¹' (f '' s) := by

  -- Получаем x : α и hx : x ∈ s. Цель x ∈ f ⁻¹' (f '' s)
  -- по определению прообраза означает f x ∈ f '' s.
  intro x hx

  -- При ожидаемом типе принадлежности образу выбираем свидетель x,
  -- подтверждаем его принадлежность через hx и равенство f x = f x через rfl.
  exact ⟨x, hx, rfl⟩

-- Теперь дан элемент образа прообраза; нужно показать его принадлежность u.
example (f : α → β) (u : Set β) : f '' (f ⁻¹' u) ⊆ u := by

  -- Вводим y и извлекаем из его принадлежности образу x,
  -- hx : x ∈ f ⁻¹' u и равенство f x = y. Шаблон rfl заменяет y на f x;
  -- текущая цель — f x ∈ u.
  rintro y ⟨x, hx, rfl⟩

  -- По определению прообраза hx уже имеет тип f x ∈ u,
  -- поэтому подтверждает оставшуюся цель без новых данных.
  exact hx

/- 1. image_bound_equivalence

Дано:
  (f : α → β) (s : Set α) (u : Set β)
Докажи:
  f '' s ⊆ u ↔ s ⊆ f ⁻¹' u
В этом задании докажи обе стороны по определениям, затем сравни с леммой.
-/
-- Моё прочтение: Образ f множества I включен в другое множества II титт, когда множество I включено в прообраз множества II при f.
-- Здесь напиши theorem image_bound_equivalence с собственными параметрами и доказательством.

theorem image_bound_equivalence
  (f : α -> β)
  (s : Set α)
  (u : Set β) :
  f '' s ⊆ u <-> s ⊆ f ⁻¹' u := by
  simp only [image, preimage, subset_def]
  constructor
  rintro h
  intro a hxs
  simp only [mem_ofPred] at *
  set b := f a with ← hb
  specialize h b
  have : ∃ a ∈ s, f a = b := by
    apply Exists.intro a
    simp only [hxs, hb]
    trivial
  replace h := h this
  exact h
  intro h x hx
  simp only [mem_ofPred] at *
  obtain ⟨a, ⟨hxl, hxr⟩⟩ := hx
  specialize h a hxl
  simp only [hxr] at h
  exact h

theorem image_bound_equivalence_short
  (f : α -> β)
  (s : Set α)
  (u : Set β) :
  f '' s ⊆ u <-> s ⊆ f ⁻¹' u := by
  simp only [image_subset_iff]

/- 2. recover_source

Дано:
  (f : α → β) (hf : Injective f) (s : Set α)
Докажи:
  f ⁻¹' (f '' s) = s
Напиши доказательство через два включения и ещё одно — через опорное имя.
-/
-- Моё прочтение: прообраз при f образа f множества равен этому же самому множеству, если f инъективна.
-- Здесь напиши theorem recover_source с собственными параметрами и доказательством.

theorem recover_source
  (f : α -> β)
  (hf : Injective f)
  (s : Set α) :
  f ⁻¹' (f '' s) = s := by
  --set sl := f ⁻¹' f '' s with hsl
  simp only [Subset.antisymm_iff] at *
  simp only [subset_preimage_image, and_true]
  unfold Injective at *
  simp only [preimage, image, mem_ofPred]
  intro a ha
  simp only [mem_ofPred] at ha
  obtain ⟨a_1, ⟨hal, har⟩⟩ := ha
  replace hf := @hf a a_1 har.symm
  rw [hf.symm] at hal
  exact hal

/- 3. recover_target

Дано:
  (f : α → β) (hf : Surjective f) (u : Set β)
Докажи:
  f '' (f ⁻¹' u) = u

-/
-- Моё прочтение: образ прообраза множества при переходе f равен самому себе.
-- Здесь напиши theorem recover_target с собственными параметрами и доказательством.

theorem recover_target
  (f : α -> β)
  (hf : Surjective f)
  (u : Set β) :
  f '' (f ⁻¹' u) = u := by
  simp only [Subset.antisymm_iff]
  simp only [image_preimage_subset, true_and]
  intro x hx
  simp only [image, preimage, mem_ofPred]
  unfold Surjective at hf
  specialize hf x
  obtain ⟨a, hf⟩ := hf
  apply Exists.intro a
  simp only [hf, and_true, hx]

/- 4. pull_bound_back

Дано:
  (f : α → β) (s t : Set α) (hf : Injective f) (h : f '' s ⊆ f '' t)
Докажи:
  s ⊆ t
Применение: используй уже доказанные результаты или их библиотечные аналоги.
-/
-- Моё прочтение: если проорбаз множества s при f включен в прообраз множества t при f, и f для одинаковых значений аргумента возвращает одинаковые значения, то множество s является подмножеством множества t.
-- Здесь напиши theorem pull_bound_back с собственными параметрами и доказательством.

theorem pull_bound_back
  (f : α -> β)
  (s t : Set α)
  (hf : Injective f)
  (h : f '' s ⊆ f '' t):
  s ⊆ t := by
  simp only [image_bound_equivalence_short] at h
  have hft := recover_source f hf t
  rw [hft.symm]
  exact h


/- Проверка по памяти (закрой опорные имена и примеры).
1. По памяти допиши условия двух равенств.
2. В какую сторону применять image_subset_iff при цели f '' s ⊆ u?
   mpr
3. Вернись к №44.1 и №46.3 и повтори без старого текста.
-/

end DrillLean.Functions.Lesson48
