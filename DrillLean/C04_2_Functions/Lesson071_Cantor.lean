import Mathlib

set_option autoImplicit false

open Set Function Classical

namespace DrillLean.C04_2_Functions.Lesson071

variable {α β γ I : Type*}

/-!
Урок 71. Итог: диагональное множество и теорема Кантора

Цель: собрать работу с множествами и сюръективностью в законченную теорему.
Перед началом: C04_1_Sets №52–59; C04_2_Functions №60–70.

В этом уроке f : α → Set α сопоставляет каждому элементу x : α
множество f x : Set α. Значение f x — множество элементов того же типа,
поэтому выражение x ∈ f x имеет смысл. Определение diagonal f задаёт
множество тех x, которые не принадлежат соответствующему им множеству f x.
Принадлежность x ∈ diagonal f по определению раскрывается в x ∉ f x.

Главное утверждение упражнений состоит в отсутствии сюръективной функции
такого типа. Здесь важно правильно читать Surjective f: каждый возможный
результат теперь является целым множеством, а прообраз — элементом α.
Два примера ниже отдельно повторяют перенос принадлежности по равенству
множеств и применение доказательства отрицания; диагональное рассуждение
в них не выполняется.

В заданиях о diagonal используй определения и собственное рассуждение,
а не готовую теорему Кантора. Раздел Mathematics in Lean о теореме
Шрёдера–Бернштейна остаётся дальнейшим чтением и не требуется для завершения урока.

-/
-- Set.mem_setOf_eq имеет заключение (x ∈ {y | P y}) = P x.
-- Принадлежность множеству, заданному условием, совпадает с этим условием
-- после подстановки x. В текущей библиотеке это прежнее имя mem_ofPred_eq.
#check Set.mem_setOf_eq
-- Set.mem_range связывает y ∈ range f с ∃ x, f x = y.
-- Тип y совпадает с типом результатов функции; здесь результат может быть множеством.
#check Set.mem_range
-- Function.Surjective f раскрывается в ∀ y, ∃ x, f x = y.
-- При f : α → Set α квантор y рассматривает произвольное множество y : Set α.
#check Function.Surjective
-- congrArg k h переносит равенство h : a = b через функцию k
-- и даёт k a = k b. Функция и доказательство равенства — разные аргументы.
#check congrArg

-- diagonal принимает функцию f и возвращает множество элементов α.
-- Внутри {x | ...} переменная x задаёт проверяемый элемент,
-- а x ∉ f x — условие его включения в новое множество.
def diagonal (f : α → Set α) : Set α := {x | x ∉ f x}

theorem diag_exists
    (f : α → Set α) :
    ∃ S : Set α, ∀ x : α, x ∈ S ↔ x ∉ f x := by
    constructor
    intro x
    constructor
    intro h
    set w := (f x)ᶜ with hw
    change x ∈ w at h
    rw [hw] at h
    exact h
    intro h
    change x ∉ (f x)
    exact h



-- Даны равенство множеств h и принадлежность hx. Цель относится к t,
-- а имеющееся доказательство — к s.
example (s t : Set α) (h : s = t) (x : α) (hx : x ∈ s) : x ∈ t := by
  -- Обратное направление h заменяет t на s в цели.
  -- Теперь требуется x ∈ s; само hx не меняется.
  rw [← h]
  -- hx имеет тип x ∈ s, совпадающий с преобразованной целью.
  exact hx


-- Даны правило hpq : P → Q и доказательство невозможности Q.
-- Нужно показать, что предположение P приводит к противоречию.
example (P Q : Prop) (hpq : P → Q) (hnq : ¬ Q) : ¬ P := by
  -- Отрицание ¬P раскрывается в P → False.
  -- Вводим hp : P; теперь цель — False.
  intro hp
  -- hpq hp имеет тип Q. Доказательство hnq : ¬Q — это Q → False;
  -- оно принимает полученный факт Q и даёт нужное противоречие.
  exact hnq (hpq hp)


/- 1. surjection_from_full_range

Дано:
  (f : α → β) (h : range f = univ)
Докажи:
  Surjective f
Повторение без просмотра №67.
-/
-- Моё прочтение: Если область определения функция содержит все возможные значения аргумента, функция сюръективна
-- Здесь напиши theorem surjection_from_full_range с собственными параметрами и доказательством.

theorem surjection_from_full_range
(f : α -> β)
(h : range f = univ) : Surjective f := by
  exact range_eq_univ.mp h

/- 2. injective_from_recovery

Дано:
  (f : α → β) (h : ∀ s : Set α, f ⁻¹' (f '' s) = s)
Докажи:
  Injective f
Обратное направление к №65.2. Сигнатуру и доказательство напиши самостоятельно.
-/
-- Моё прочтение: Если для любого множества аргументов прообраз при f от образа f на этом множестве равен изначальному множеству, функция инъективна.
-- Здесь напиши theorem injective_from_recovery с собственными параметрами и доказательством.
#print Function.Surjective
#print Function.Injective
#check' Set.ext_iff

theorem injective_from_recovery
  (f : α → β)
  (h : ∀ s : Set α, f ⁻¹' (f '' s) = s) :
  Injective f := by
  unfold Injective
  intro a1 a2 ha12
  unfold preimage at h
  unfold image at h
  dsimp at h
  set s : Set α := {a1}
  have h_all := h s
  rw [Set.ext_iff] at h_all
  simp only [Set.mem_ofPred_eq] at h_all
  have h_all_1 := (h_all a1).mpr
  have h_all_2 := (h_all a2).mp
  rw [ha12] at h_all_1
  have : a1 ∈ s := by
    rfl
  specialize h_all_1 this
  specialize h_all_2 h_all_1
  have hf := mem_singleton_iff.mp h_all_2
  exact hf.symm

/- 3. diagonal_differs_at_every_index

Дано:
  (f : α → Set α) (a : α)
Докажи:
  diagonal f ≠ f a

-/
-- Моё прочтение: диагональная функция не равна исходной
-- Здесь напиши theorem diagonal_differs_at_every_index с собственными параметрами и доказательством.

--#check' Set.ext_iff
--#check compl_iff
-- #check notMem_ofPred_iff
-- #check notMem_iff
-- #check compl_iff_not

theorem diagonal_differs_at_every_index
  (f : α → Set α)
  (a : α) :
  diagonal f ≠ f a := by
  unfold diagonal
  intro h
  have : {x | x ∉ f x} = {x | x ∈ (f x) ᶜ} := by
    simp only [mem_compl_iff]
  rw [this] at h
  clear this
  simp only [Set.ext_iff] at h
  specialize h a
  dsimp at h
  simp only [mem_compl_iff, not_iff_self] at h

/- 4. cantor_no_surjection

Дано:
  (f : α → Set α)
Докажи:
  ¬ Surjective f
Завершающая теорема. Можно использовать №3; дополнительных условий на α нет.
-/
-- Моё прочтение: не существует сюръективной функции, отображающей элемент в множество элементов этого типа
-- Здесь напиши theorem cantor_no_surjection с собственными параметрами и доказательством.

theorem cantor_no_surjection
(f : α → Set α) : ¬ Surjective f := by
  unfold Surjective
  intro h
  set d := diagonal f with hd
  specialize h d
  unfold d at h
  obtain ⟨a, h⟩ := h
  replace h := h.symm
  have := diagonal_differs_at_every_index f a
  contradiction

/- Проверка по памяти (закрой опорные имена и примеры).
1. Восстанови без файла определения image, preimage, range, Injective, Surjective,
LeftInverse и RightInverse.
2. Повтори №65.4, №66.2 и №69.4 после двух других занятий.
3. Для новой задачи сначала определи: равенство функций, равенство множеств,
универсальное свойство или выбор свидетеля — что именно нужно доказать?
-/

end DrillLean.C04_2_Functions.Lesson071
