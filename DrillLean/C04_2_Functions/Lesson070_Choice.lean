import Mathlib

set_option autoImplicit false
--set_option pp.profs

open Set Function Classical

namespace DrillLean.C04_2_Functions.Lesson070

variable {α β γ I : Type*}

/-!
Урок 70. Построение обратной через выбор

Цель: пользоваться спецификацией невычислимого выбора и отделять её от определения.
Перед началом: №61–62, 69.

Пусть P : α → Prop — свойство, а h : ∃ x, P x — доказательство существования.
Classical.choose h обозначает выбранный элемент типа α. Само выражение
возвращает элемент, не доказательство свойства. Отдельная теорема
Classical.choose_spec h имеет тип P (Classical.choose h) и подтверждает,
что выбранный элемент удовлетворяет требованию.

noncomputable def позволяет определить объект с помощью классического
выбора, для которого здесь не задаётся алгоритм вычисления. Это не отменяет
проверку типов и доказательств его свойств.

Для f : α → β конструкция chosenInverse ниже принимает y : β и проверяет,
существует ли x с f x = y. Если существует, она выбирает такой x.
Если нет, всё равно нужно вернуть элемент α; поэтому требуется [Inhabited α],
предоставляющий default : α. Это условие конструкции, а не часть определения
инъективности или сюръективности.

В записи if h : ... then ... else ... ветвь получает доказательство
проверяемого условия или его отрицания. Команда classical позволяет использовать классическое решение вопроса
об истинности условия в текущем определении.
После построения функции её свойство сформулировано отдельной теоремой
chosenInverse_spec: при доказанном существовании прообраза выбранный аргумент
действительно отображается в y.

-/
-- Classical.choose принимает доказательство h : ∃ x, P x и возвращает x : α.
-- Выбранный элемент записывается как Classical.choose h.
#check' Classical.choose
-- Classical.choose_spec h доказывает P (Classical.choose h).
-- Так условие существования связывается с конкретным выбранным элементом.
#check' Classical.choose_spec

-- selectWitness — локальное имя для выбора элемента с заданным свойством.
-- Результат имеет тип α; P и доказательство существования h — его параметры.
noncomputable def selectWitness (P : α → Prop) (h : ∃ x, P x) : α :=
  -- Возвращаем элемент, выбранный из h. Невычислимость относится
  -- к способу получения элемента, а не к наличию доказательства P для него.
  Classical.choose h

-- Цель утверждает свойство элемента, возвращённого selectWitness.
example (P : α → Prop) (h : ∃ x, P x) : P (selectWitness P h) := by
  -- После раскрытия selectWitness цель — P (Classical.choose h).
  -- Именно такой тип имеет Classical.choose_spec h.
  exact Classical.choose_spec h

-- Нужно вернуть элемент α для любого y : β, даже если у y нет прообраза.
-- Inhabited α обеспечивает запасной элемент default.
noncomputable def chosenInverse [Inhabited α] (f : α → β) (y : β) : α := by
  -- Разрешаем классическое решение вопроса, существует ли прообраз y.
  -- Тип результата остаётся α.
  classical
  -- В ветви then h доказывает ∃ x, f x = y, поэтому choose h возвращает
  -- подходящий x : α. В ветви else возвращается default : α.
  -- Обе ветви имеют требуемый тип α.
  exact if h : ∃ x, f x = y then Classical.choose h else default
#check' chosenInverse

-- Спецификация рассматривает случай, когда существование прообраза
-- уже подтверждено hy. Требуется проверить значение f на выбранном аргументе.
theorem chosenInverse_spec
  [Inhabited α]
  (f : α → β) (y : β)
  (hy : ∃ x, f x = y) :
  f (chosenInverse f y) = y := by
  -- Используем ту же классическую проверку условия, что в определении chosenInverse.
  classical
  -- Раскрываем chosenInverse. Доказательство hy подтверждает условие if,
  -- поэтому dite_eq_left выбирает ветвь с Classical.choose hy.
  -- Остаётся доказать f (Classical.choose hy) = y.
  simp only [chosenInverse, dite_eq_left hy]
  -- Для свойства fun x => f x = y теорема choose_spec hy
  -- доказывает ровно f (Classical.choose hy) = y. Это завершает спецификацию.
  have := Classical.choose_spec hy
  exact this

/- 1. chosen_is_left

Дано:
  [Inhabited α] (f : α → β) (hf : Injective f)
Докажи:
  LeftInverse (chosenInverse f) f

-/
-- Моё прочтение:
-- Здесь напиши theorem chosen_is_left с собственными параметрами и доказательством.

----

theorem chosen_is_left
  [Inhabited α]
  (f : α -> β)
  (hf : Injective f) :
  LeftInverse (chosenInverse f) f := by
  unfold Injective at *
  unfold LeftInverse at *
  intro a
  unfold chosenInverse
  split
  rename_i h
  let wh := choose h
  have hw := choose_spec h
  have hf1 := @hf wh a hw
  exact hf1
  rename_i h
  rw [not_exists] at h
  replace h := h a
  absurd h
  rfl


/- 2. chosen_is_right

Дано:
  [Inhabited α] (f : α → β) (hf : Surjective f)
Докажи:
  RightInverse (chosenInverse f) f

-/
-- Моё прочтение:
-- Здесь напиши theorem chosen_is_right с собственными параметрами и доказательством.

theorem chosen_is_right
  [Inhabited α]
  (f : α → β)
  (hf : Surjective f) :
  RightInverse (chosenInverse f) f := by
  intro x
  unfold chosenInverse
  split
  rename_i h
  let w := choose h
  have hw := choose_spec h
  exact hw
  rename_i h
  rw [not_exists] at h
  unfold Surjective at *
  replace hf := hf x
  rename_i inst
  obtain ⟨a, hf⟩ := hf
  specialize h a
  absurd h hf
  simp only [not_false_eq_true]


/- 3. left_exactly_when_injective

Дано:
  [Inhabited α] (f : α → β)
Докажи:
  LeftInverse (chosenInverse f) f ↔ Injective f

Используй №1 и результат предыдущего урока.
-/
-- Моё прочтение:
-- Здесь напиши theorem left_exactly_when_injective с собственными параметрами и доказательством.

#check' chosen_is_left

theorem left_exactly_when_injective
  [Inhabited α]
  (f : α → β) :
  LeftInverse (chosenInverse f) f ↔ Injective f := by
  --unfold LeftInverse
  apply symm
  constructor
  intro h
  exact chosen_is_left f h
  intro h
  unfold Injective
  intro a1 a2 ha
  have hi := h.injective
  unfold Injective at hi
  specialize @hi a1 a2 ha
  exact hi

/- 4. right_exactly_when_surjective

Дано:
  [Inhabited α] (f : α → β)
Докажи:
  RightInverse (chosenInverse f) f ↔ Surjective f

-/

theorem right_exactly_when_surjective
  [Inhabited α] (f : α → β) :
  RightInverse (chosenInverse f) f ↔ Surjective f := by
  symm
  constructor
  apply chosen_is_right
  intro h
  exact h.surjective


-- Моё прочтение:
-- Здесь напиши theorem right_exactly_when_surjective с собственными параметрами и доказательством.

/- Проверка по памяти (закрой опорные имена и примеры).
1. Как различаются типы choose h и choose_spec h?
2. Зачем здесь Inhabited и noncomputable?
3. Может ли выбранный прообраз существовать у каждого y для несюръективной f?
-/

end DrillLean.C04_2_Functions.Lesson070
