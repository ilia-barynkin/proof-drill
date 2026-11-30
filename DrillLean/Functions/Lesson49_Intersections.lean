import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Functions.Lesson49

variable {α β γ I : Type*}

/-!
Урок 49. Образ пересечения: где нужны условия

Цель: различать верные включения, условные равенства и ложные обобщения.
Перед началом: №37, 44, 47–48.

Пусть f : α → β и s, t : Set α. Если аргумент x лежит одновременно
в s и t, одно значение f x принадлежит обоим образам. Это объясняет
безусловное включение f '' (s ∩ t) ⊆ (f '' s) ∩ (f '' t).

Принадлежность правой части устроена иначе: для одного y могут отдельно
существовать аргумент из s и аргумент из t с этим значением. Определение
образа само по себе не утверждает, что эти аргументы совпадают.
Поэтому у теоремы о равенстве образов пересечения есть дополнительное
условие инъективности; у теоремы о включении такого условия нет.

В примерах также используются два конечных типа. Bool имеет разные
элементы false и true, а Unit — единственный элемент (). Функция
fun _b : Bool => () игнорирует аргумент: её значения вычисляются одинаково
на обоих элементах Bool. Так можно отдельно наблюдать различие аргументов
и совпадение значений, не смешивая эти два утверждения.

В комментариях знак ⊢ обозначает текущую цель — то, что ещё нужно доказать.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/
-- #check показывает тип объявления; эта команда не доказывает цель.
-- Set.image_inter_subset f s t даёт
-- f '' (s ∩ t) ⊆ (f '' s) ∩ (f '' t) для любой функции f.
#check' Set.image_inter_subset
-- Set.image_inter принимает hf : Injective f и доказывает
-- f '' (s ∩ t) = (f '' s) ∩ (f '' t). Условие относится ко всей функции.
#check' Set.image_inter
-- Set.image_sdiff принимает hf : Injective f, затем s и t,
-- и даёт f '' (s \ t) = (f '' s) \ (f '' t). sdiff в имени относится к разности множеств.
#check' Set.image_sdiff
-- Set.image_inter_preimage f s u, где u : Set β, доказывает
-- f '' (s ∩ f ⁻¹' u) = (f '' s) ∩ u. Здесь второе условие уже задано
-- через значение f, поэтому предположение инъективности не требуется.
#check' Set.image_inter_preimage

-- Нужно перенести принадлежность образу пересечения в две принадлежности образам.
example (f : α → β) (s t : Set α) : f '' (s ∩ t) ⊆ f '' s ∩ f '' t := by
  -- Вводим произвольное y и извлекаем его прообраз x с hx : x ∈ s ∩ t.
  -- Равенство f x = y позволяет заменить y на f x.
  -- Цель теперь: ⊢ f x ∈ f '' s ∩ f '' t.
  rintro y ⟨x, hx, rfl⟩
  -- Ожидается конъюнкция двух принадлежностей, поэтому внешние скобки
  -- собирают два доказательства. В первом образе выбираем свидетель x
  -- с hx.1 : x ∈ s, во втором — тот же x с hx.2 : x ∈ t.
  -- Оба равенства значений имеют вид f x = f x и доказываются rfl.
  exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩


-- Здесь цель утверждает различие двух конкретных элементов Bool.
example : (false : Bool) ≠ true := by
  -- decide вычисляет разрешимую проверку равенства конструкторов Bool.
  -- Она подтверждает, что false и true различны, и даёт доказательство отрицания.
  decide

-- У одной постоянной функции сравниваются значения на разных аргументах.
example : (fun _b : Bool => ()) false = (fun _b : Bool => ()) true := by
  -- Оба применения fun вычисляются в (). Цель становится () = (),
  -- поэтому rfl доказывает равенство значений.
  rfl


/- 1. injective_image_intersection

Дано:
  (f : α → β) (hf : Injective f) (s t : Set α)
Докажи:
  f '' (s ∩ t) = (f '' s) ∩ (f '' t)
Сначала через свидетелей; затем вызови лемму.
-/
-- Моё прочтение: отображение инъективной функции сохраняет пересечение
-- Здесь напиши theorem injective_image_intersection с собственными параметрами и доказательством.

theorem injective_image_intersection
  (f : α -> β)
  (hf : Injective f)
  (s t : Set α) :
  f '' (s ∩ t) = (f '' s) ∩ (f '' t) := by
  simp only [image, inter_def]
  unfold Injective at *
  ext x
  simp only [mem_ofPred]
  constructor
  rintro ⟨a, ⟨⟨hll, hlr⟩, hr⟩⟩
  have _1 : (∃ a ∈ s, f a = x) := by
    apply Exists.intro a
    simp only [hll, true_and]
    exact hr
  have _2 : ∃ a ∈ t, f a = x := by
    apply Exists.intro a
    simp only [hlr, true_and]
    exact hr
  simp only [_1, _2, true_and]
  intro ⟨hl, hr⟩
  obtain ⟨a, ⟨hll, hlr⟩⟩ := hl
  obtain ⟨a', ⟨hrl, hrr⟩⟩ := hr
  specialize @hf a a'
  simp only [hlr, hrr] at hf
  simp only [forall_const] at hf
  simp only [hf] at *
  apply Exists.intro a'
  simp only [hll, hrl, true_and]
  exact hlr

theorem injective_image_intersection_short
  (f : α -> β)
  (hf : Injective f)
  (s t : Set α) :
  f '' (s ∩ t) = (f '' s) ∩ (f '' t) := by
    exact image_inter hf

/- 2. intersection_counterexample

Дано:
  Дополнительных параметров нет.
Докажи:
  let f : Bool → Unit := fun _ => ();
  f '' (({false} : Set Bool) ∩ {true}) ≠ (f '' {false}) ∩ (f '' {true})
Запиши утверждение с let как показано или введи f отдельным def. Докажи неравенство множеств.
-/
-- Моё прочтение:
-- Здесь напиши theorem intersection_counterexample с собственными параметрами и доказательством.

#check' Bool.compl_singleton

theorem intersection_conterexample :
  let f : Bool → Unit := fun _ => ();
  f '' (({false} : Set Bool) ∩ {true}) ≠ (f '' {false}) ∩ (f '' {true}) := by
  intro f
  set b_0 : Set Bool := {true} with hb0
  set b_1 : Set Bool  := {false} with hb1

  have : b_0 ∩ b_1 = ∅ := by
    have : b_0 = b_1ᶜ := by
      grind
    grind
  by_contra! h
  have : f '' (b_1 ∩ b_0) = ∅ := by
    grind
  simp [this] at h
  clear this
  set un := () with hun
  have hia : f '' {false} = f '' {true} := by
    simp only [image]
    ext x
    simp only [mem_singleton_iff, and_true, exists_eq, ofPred_true, mem_univ]
  rw [hia] at h
  simp [b_0] at h

/- 3. injective_image_difference

Дано:
  (f : α → β) (hf : Injective f) (s t : Set α)
Докажи:
  f '' (s \ t) = (f '' s) \ (f '' t)
Применение библиотечной леммы: новое имя уже приведено выше.
-/
-- Моё прочтение: образ инъективной функции сохраняет разность множеств
-- Здесь напиши theorem injective_image_difference с собственными параметрами и доказательством.

theorem injective_image_difference
  (f : α -> β)
  (hf : Injective f)
  (s t : Set α) :
  (f '' (s \ t) = (f '' s) \ (f '' t)) := by
  simp only [image_sdiff hf]

/- 4. filter_before_or_after

Дано:
  (f : α → β) (s : Set α) (u : Set β)
Докажи:
  f '' (s ∩ f ⁻¹' u) = (f '' s) ∩ u
Здесь инъективности нет. Объясни в своём комментарии, почему условие отличается от №1.
-/

-- Моё прочтение: образ f пересечения множества s и прообраза u при f в общем случае равен пересечению u и образа s при f. В случае неинъективной функции нельзя гарантировать, что образ пересечения двух множеств равен пересечению их образов, поэтому для того, чтобы равенство выполнялось, надо заменить любое из двух множеств его прообразом при f, т.о. одно множество всегда отображается в множество значений f, а образ прообраза отображается в исходное множество, т.о. на пересечение множеств не накладывается необходимость инъективности f, т.к. слева и справа одинаковые операции над множествами.
-- Здесь напиши theorem filter_before_or_after с собственными параметрами и доказательством.
theorem filter_before_or_after
  (f : α -> β)
  (s : Set α)
  (u : Set β):
  f '' (s ∩ f ⁻¹' u) = (f '' s) ∩ u := by
  simp only [image_inter_preimage]

/- Проверка по памяти (закрой опорные имена и примеры).
1. Выпиши по памяти законы для образа ∪, ∩ и разности вместе с условиями.
2. Что именно ломается в №2? функция не инъективная
3. Почему две принадлежности образам ещё не дают общего свидетеля? если функция неинъективная, то два элемента, образы которых одинаковы, могут валяться в непересекающихся множествах.
-/

end DrillLean.Functions.Lesson49
