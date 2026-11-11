import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.Discrete.Lesson84

/-!
Урок 84. Списки: рекурсия, отображение и разворот

Цель: доказать законы рекурсивных операций со списками.
Предпосылки: №75; структурная индукция, Function.comp, полиморфные типы.
Chain демонстрирует собственный индуктивный тип. Далее используются List,
чтобы были доступны [] и ::. Рекурсивные app, mmap, rev — учебные определения.
При индукции по списку два случая: [] и a::as; гипотеза относится к хвосту.
Внутри урока разрешено использовать собственные ранее доказанные теоремы.

Источник: Mathematics in Lean, разделы 6.3.
Разбор и рисунки: README.md; точные леммы: Cheatsheet.md.
Прочитай примеры, затем сам напиши сигнатуры theorem и доказательства.
-/

#check List.rec
#check List.cons.inj
#check List.append_assoc
#check List.map_map

inductive Chain (α : Type*) where
  | nil : Chain α
  | cons : α → Chain α → Chain α
def app {α : Type*} : List α→List α→List α
  | [], bs => bs
  | a::as, bs => a::app as bs
def mmap {α β : Type*} (f : α→β) : List α→List β
  | [] => []
  | a::as => f a::mmap f as
def rev {α : Type*} : List α→List α
  | [] => []
  | a::as => rev as ++ [a]
example {α : Type*} (as : List α) : app as []=as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [app, ih]
example {α β γ : Type*} (f : α→β) (g : β→γ) (as : List α) :
    mmap g (mmap f as) = mmap (g∘f) as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [mmap, ih]

/- 1. append_associative
Дано:
  {α : Type*} (as bs cs : List α)
Докажи:
  app (app as bs) cs = app as (app bs cs)

-/
-- Моё прочтение:
-- Здесь напиши theorem append_associative с собственными параметрами и доказательством.

/- 2. map_append
Дано:
  {α β : Type*} (f : α→β) (as bs : List α)
Докажи:
  mmap f (app as bs) = app (mmap f as) (mmap f bs)

-/
-- Моё прочтение:
-- Здесь напиши theorem map_append с собственными параметрами и доказательством.

/- 3. reverse_append
Дано:
  {α : Type*} (as bs : List α)
Докажи:
  rev (as++bs) = rev bs++rev as
Обрати внимание на порядок bs и as справа.
-/
-- Моё прочтение:
-- Здесь напиши theorem reverse_append с собственными параметрами и доказательством.

/- 4. reverse_involution
Дано:
  {α : Type*} (as : List α)
Докажи:
  rev (rev as) = as
Синтез: используй reverse_append.
-/
-- Моё прочтение:
-- Здесь напиши theorem reverse_involution с собственными параметрами и доказательством.

/- Проверка по памяти: Почему ++ не коммутативна? Воспроизведи №75 own_add_assoc и сравни форму индукции. -/

end DrillLean.Discrete.Lesson84
