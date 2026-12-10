import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.C04_3_SchroederBernstein.Lesson074

/-!
Урок 74. Сборка доказательства Кантора–Бернштейна
Источник: Mathematics in Lean, 4.3 The Schröder–Bernstein theorem.

Предпосылки: №73. Определения повторены, поэтому файл компилируется отдельно.
Цель: самостоятельно доказать свойства подготовленной конструкции,
а затем сформулировать существование биекции с нужными условиями.

layer f g n : Set α — слой с номером n, region f g : Set α — объединение
всех слоёв, candidate f g : α → β — функция, заданная двумя ветвями.
Эти определения сами не являются доказательствами свойств candidate.
Injective (candidate f g), Surjective (candidate f g) и Bijective (candidate f g)
— отдельные утверждения, которые нужно отличать от самой функции.

Инъективность сравнивает две точки исходного типа при равенстве их образов.
Сюръективность требует прообраз для любого элемента целевого типа.
По определению Bijective соединяет два этих свойства знаком ∧.
В заключении ∃ h : α → β, Bijective h буква h обозначает выбранную функцию;
помимо неё нужно доказательство её биективности.

В определении candidate есть условие [Nonempty β], необходимое invFun g.
В формулировке теоремы о двух инъекциях такого условия нет.
Различие условий конструкции и итогового утверждения нужно учитывать
в самостоятельном доказательстве, не добавляя гипотезу в итоговую теорему.

Ниже разобраны только два готовых факта: раскрытие ветви candidate
при данном условии и невозможность попадания значения g в начальный слой.
Можно пользоваться своими предыдущими заданиями. В этом уроке не вызывай
библиотечную теорему Кантора–Бернштейна: требуется реконструкция доказательства.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

-- Bijective — определение свойства функции: Injective f ∧ Surjective f.
-- #check показывает его тип, но не доказывает биективность выбранной функции.
#check Function.Bijective
-- leftInverse_invFun использует инъективность g, чтобы доказать
-- invFun g (g y) = y для любого y. Это направление отличается от invFun_eq.
#check Function.leftInverse_invFun
-- isEmpty_or_nonempty α даёт IsEmpty α ∨ Nonempty α: либо в типе нет
-- элементов, либо существует элемент. Это утверждения о типе α, не о Set α.
#check isEmpty_or_nonempty

noncomputable section
open Classical

-- Слой с номером 0 исключает весь образ g; следующий строится двумя образами.
def layer {α β : Type*} (f : α → β) (g : β → α) : ℕ → Set α
  | 0 => univ \ g '' univ
  | n + 1 => g '' (f '' layer f g n)

-- region объединяет семейство слоёв в одно множество элементов α.
def region {α β : Type*} (f : α → β) (g : β → α) : Set α := ⋃ n, layer f g n

-- Обе ветви if имеют тип β; выбранная обратная использует Nonempty β.
def candidate {α β : Type*} [Nonempty β] (f : α → β) (g : β → α) (x : α) : β :=
  if x ∈ region f g then f x else invFun g x

example {α β : Type*} [Nonempty β] (f : α → β) (g : β → α)
    {x : α} (hx : x ∉ region f g) : candidate f g x = invFun g x := by
  -- hx отрицает условие if. После раскрытия candidate упрощение
  -- выбирает else, и обе стороны равенства становятся invFun g x.
  simp [candidate, hx]

example {α β : Type*} (f : α → β) (g : β → α) (y : β) :
    g y ∉ layer f g 0 := by
  -- Цель — отрицание принадлежности. Принимаем предполагаемое
  -- h : g y ∈ layer f g 0; теперь нужно вывести False.
  intro h
  -- Нулевой слой раскрывается в univ \ g '' univ, поэтому
  -- h.2 : g y ∉ g '' univ. Оно принимает доказательство принадлежности
  -- этому образу и выдаёт False.
  -- ⟨y, mem_univ y, rfl⟩ доказывает g y ∈ g '' univ: прообраз — y,
  -- он лежит в полном множестве, а требуемое равенство g y = g y даёт rfl.
  -- Применение h.2 к этому доказательству завершает цель False.
  exact h.2 ⟨y, mem_univ y, rfl⟩

/- 1. outside_right_inverse
Дано:
  {α β : Type*} [Nonempty β] (f : α → β) (g : β → α) {x : α} (hx : x ∉ region f g)
Докажи:
  g (invFun g x) = x
Воспроизведи №73 без импортирования его решений.
-/
-- Моё прочтение:
-- Здесь напиши theorem outside_right_inverse и доказательство.

/- 2. candidate_injective
Дано:
  {α β : Type*} [Nonempty β] (f : α → β) (g : β → α) (hf : Injective f)
Докажи:
  Injective (candidate f g)

-/
-- Моё прочтение:
-- Здесь напиши theorem candidate_injective и доказательство.

/- 3. candidate_surjective
Дано:
  {α β : Type*} [Nonempty β] (f : α → β) (g : β → α) (hg : Injective g)
Докажи:
  Surjective (candidate f g)

-/
-- Моё прочтение:
-- Здесь напиши theorem candidate_surjective и доказательство.

/- 4. bernstein_reconstructed
Дано:
  {α β : Type*} {f : α → β} {g : β → α} (hf : Injective f) (hg : Injective g)
Докажи:
  ∃ h : α → β, Bijective h

-/
-- Моё прочтение:
-- Здесь напиши theorem bernstein_reconstructed и доказательство.

/- По памяти: Объясни смешанный случай инъективности без Lean. Зачем рассматривать n=0 отдельно в сюръективности? -/

end

end DrillLean.C04_3_SchroederBernstein.Lesson074
