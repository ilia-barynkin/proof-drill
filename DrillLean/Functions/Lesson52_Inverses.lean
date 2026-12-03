import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson52

variable {α β γ I : Type*}

/-!
Урок 52. Левая и правая обратные

Цель: связать обратимость с инъективностью и сюръективностью.
Перед началом: №43–45; №48 для связи с образами.

Пусть f : α → β и g : β → α. Функция g идёт в обратную сторону по типам,
но одного этого ещё недостаточно, чтобы она отменяла действие f.
Function.LeftInverse g f по определению требует ∀ x, g (f x) = x:
после применения f функция g возвращает исходный аргумент.
Function.RightInverse g f требует ∀ y, f (g y) = y:
после выбора g y функция f возвращает исходное значение y.

В обеих записях предполагаемая обратная g указана первой. Различается
порядок применения функций в требуемом равенстве. Если hl : LeftInverse g f,
то hl x доказывает g (f x) = x; если hr : RightInverse g f, то hr y
доказывает f (g y) = y. Эти утверждения не следует отождествлять.

Опорные теоремы связывают указанные свойства с инъективностью и
сюръективностью f. Запись с точкой hl.injective применяет теорему
к уже имеющемуся доказательству hl; она не является отдельной тактикой.

В комментариях знак ⊢ обозначает текущую цель — то, что ещё нужно доказать.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/
-- #check показывает тип объявления; эта команда не доказывает цель.
-- LeftInverse — определение свойства пары функций.
-- При заданных g и f оно возвращает утверждение ∀ x, g (f x) = x.
#check' Function.LeftInverse
-- RightInverse g f раскрывается в ∀ y, f (g y) = y.
-- Аргумент y имеет тип β, тогда как x в LeftInverse имеет тип α.
#check' Function.RightInverse
-- Function.LeftInverse.injective принимает доказательство LeftInverse g f
-- и возвращает Injective f. В записи hl.injective аргументом служит hl.
#check' Function.LeftInverse.injective
-- Function.RightInverse.surjective принимает RightInverse g f
-- и возвращает Surjective f; доказательство правой обратимости — явный аргумент.
#check' Function.RightInverse.surjective
-- Если hl : LeftInverse g f, то hl.comp_eq_id доказывает g ∘ f = id.
-- id — тождественная функция; теорема выражает поточечное свойство
-- обратимости как равенство целых функций.
#check Function.LeftInverse.comp_eq_id

-- Нужно проверить, что вычитание 6 отменяет прибавление 6 на целых числах.
example : LeftInverse (fun n : ℤ => n - 6) (fun n : ℤ => n + 6) := by
  -- По определению LeftInverse вводим произвольное n : ℤ.
  -- Нужно вернуть n после последовательного применения двух функций.
  intro n
  -- Вычисляем обе локальные функции. change показывает
  -- то же требование как равенство целочисленных выражений.
  change n + 6 - 6 = n
  -- Арифметика целых чисел подтверждает, что +6 и -6 взаимно сокращаются.
  omega

-- Теперь дано доказательство левой обратимости hl; требуется Injective f.
example (f : α → β) (g : β → α) (hl : LeftInverse g f) : Injective f := by
  -- LeftInverse.injective принимает hl и возвращает именно Injective f.
  -- Параметры функций восстанавливаются по типу hl.
  exact hl.injective

-- В третьем примере дано другое свойство — правая обратимость hr.
example (f : α → β) (g : β → α) (hr : RightInverse g f) : Surjective f := by
  -- RightInverse.surjective с аргументом hr возвращает Surjective f,
  -- что совпадает с текущей целью.
  exact hr.surjective


/- 1. left_inverse_as_composition

Дано:
  (f : α → β) (g : β → α) (hl : LeftInverse g f)
Докажи:
  g ∘ f = id
Повторение funext. Затем повтори через лемму.
-/
-- Моё прочтение: Композиция левой обратной функции f и самой f дает тождественную функцию.
-- По точкам: При последовательном применении к аргументу функции f и левой обратной для нее к результату первого применения, итоговый результат тождественно равен изначальному аргументу.
-- Здесь напиши theorem left_inverse_as_composition с собственными параметрами и доказательством.

theorem left_inverse_as_composition
  (f : α -> β)
  (g : β -> α)
  (fhl : LeftInverse g f) :
  (g ∘ f) = id := by
  unfold LeftInverse at fhl;
  funext x
  unfold comp
  specialize fhl x
  unfold id
  exact fhl

theorem left_inverse_as_composition_short
  (f : α -> β)
  (g : β -> α)
  (fhl : LeftInverse g f) :
  (g ∘ f) = id := by
  exact LeftInverse.comp_eq_id fhl

/- 2. two_sides_bijective

Дано:
  (f : α → β) (g : β → α) (hl : LeftInverse g f) (hr : RightInverse g f)
Докажи:
  Bijective f

-/
-- Моё прочтение: Если функция является одновременно левой обратной и правой обратной от f, f биективна
-- Здесь напиши theorem two_sides_bijective с собственными параметрами и доказательством.

theorem two_sides_bijective
  (f : α -> β)
  (g: β -> α)
  (hl : LeftInverse g f)
  (hr : RightInverse g f) :
  Bijective f := by
  unfold RightInverse at *
  unfold LeftInverse at *
  have hs : Surjective f := by
    unfold Surjective
    intro b
    apply Exists.intro (g b)
    specialize hr b
    exact hr
  have hi : Injective f := by
    unfold Injective at *
    intro a₁ a₂ h
    have hl₁ := hl a₁
    have hl₂ := hl a₂
    rw [hl₁.symm, hl₂.symm]
    rw [h]
  unfold Bijective
  simp only [hs, hi]
  trivial

theorem two_sides_bijective_short
  (f : α -> β)
  (g: β -> α)
  (hl : LeftInverse g f)
  (hr : RightInverse g f) :
  Bijective f := by
  exact ⟨hl.injective, hr.surjective⟩

/- 3. surjective_upgrades_left

Дано:
  (f : α → β) (g : β → α) (hl : LeftInverse g f) (hf : Surjective f)
Докажи:
  RightInverse g f

-/
-- Моё прочтение: Левая обратная функция от сюръективной функции является также правой обратной.
-- Здесь напиши theorem surjective_upgrades_left с собственными параметрами и доказательством.

theorem surjective_upgrades_left
  (f : α -> β)
  (g : β -> α)
  (hl : LeftInverse g f)
  (hf : Surjective f) :
  RightInverse g f := by
  exact LeftInverse.rightInverse_of_surjective hl hf

/- 4. inverse_unique

Дано:
  (f : α → β) (g h : β → α) (hg : LeftInverse g f) (hh : RightInverse h f)
Докажи:
  g = h

-/
-- Моё прочтение: Если у функции есть левая обратная и правая обратная, то это одна и та же функция.
-- Здесь напиши theorem inverse_unique с собственными параметрами и доказательством.
  theorem inverse_unique
  (f : α → β)
  (g h : β → α)
  (hg : LeftInverse g f)
  (hh : RightInverse h f) :
  g = h := by
    funext b
    have hfbj : Bijective f := ⟨hg.injective, hh.surjective⟩
    unfold Bijective at hfbj
    obtain ⟨hfinj, hfsrj⟩ := hfbj
    unfold Injective at hfinj
    unfold Surjective at hfsrj
    unfold RightInverse at *
    unfold LeftInverse at *
    specialize hfsrj b
    obtain ⟨a, hfab⟩ := hfsrj
    specialize hh b
    specialize hg a
    simp only [hfab.symm] at hh
    specialize @hfinj (h (f a)) a hh
    simp only [hfab] at hfinj
    simp only [hfab] at hg
    rw [hg, hfinj]


/- Проверка по памяти (закрой опорные имена и примеры).
1. Выпиши обе композиции с id без перестановки f и g.
2. Какая сторона даёт Injective f, какая — Surjective f?
3. Вспомни №43.3 и №45.3 без чтения старых решений.
-/

end DrillLean.Functions.Lesson52
