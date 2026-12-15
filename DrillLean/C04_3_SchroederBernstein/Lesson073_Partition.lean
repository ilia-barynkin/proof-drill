import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.C04_3_SchroederBernstein.Lesson073

/-!
Урок 73. Слои и переключение между двумя инъекциями
Источник: Mathematics in Lean, 4.3 The Schröder–Bernstein theorem.

Предпосылки: №72; рекурсия по ℕ, mem_image, mem_iUnion, if/then/else.
Цель: разобраться в данных конструкции и самостоятельно установить
свойства выбранной обратной на нужной части исходного типа.

Пусть f : α → β и g : β → α. Определение layer возвращает функцию
ℕ → Set α: натуральный номер выбирает множество элементов α.
Значение при 0 задаётся отдельно: univ \ g '' univ состоит из элементов α,
не входящих в образ g. В выражении g '' univ полное множество имеет тип
Set β, а в разности слева univ имеет тип Set α; типы выводятся из контекста.

На следующем шаге берётся образ предыдущего слоя сначала под f,
затем под g. Поэтому f '' layer f g n имеет тип Set β, а внешний образ
g '' (...) снова имеет тип Set α. Рекурсия меняет номер слоя, сохраняя
тип его элементов. Утверждения о взаимных свойствах слоёв ещё предстоит доказать.

Определение region объединяет все слои: его результат — одно множество
Set α, а не семейство. Принадлежность region выражает существование
номера слоя, содержащего данный элемент. Здесь индекс — натуральное число,
а элемент слоя — объект типа α; смешивать эти роли нельзя.

candidate f g — функция α → β с выбором ветви по принадлежности region.
Внутри region она возвращает f x, снаружи — invFun g x. Оба выражения
имеют тип β, поэтому результат if определён в одном типе.
[Nonempty β] необходимо выбранной обратной invFun g; определения layer
и region не нуждаются в таком условии. Наличие определения candidate
ещё не доказывает ни его инъективности, ни сюръективности.

Определения приведены готовыми, чтобы сосредоточиться на их свойствах.
В двух примерах раскрывается один шаг рекурсии и одна известная ветвь if.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

-- mem_image f s y связывает y ∈ f '' s с ∃ x ∈ s, f x = y.
-- Нужно различать выбранный прообраз x, его принадлежность s и равенство образа y.
#check Set.mem_image
-- mem_iUnion связывает принадлежность объединению с существованием индекса.
-- Для region индексом будет номер слоя, а не прообраз под f или g.
#check Set.mem_iUnion
-- invFun_eq принимает доказательство существования прообраза конкретной точки.
-- В условии этой леммы нет требования, чтобы все точки имели прообразы.
#check Function.invFun_eq

noncomputable section
open Classical

-- После f и g остаётся аргумент-номер. Ветви определения различают 0 и n+1.
def layer {α β : Type*} (f : α → β) (g : β → α) : ℕ → Set α
  | 0 => univ \ g '' univ
  | n + 1 => g '' (f '' layer f g n)

-- Связанный индекс n пробегает ℕ; результат объединения имеет тип Set α.
def region {α β : Type*} (f : α → β) (g : β → α) : Set α := ⋃ n, layer f g n

-- x — аргумент будущей функции. Условие if является утверждением x ∈ region f g.
def candidate {α β : Type*} [Nonempty β] (f : α → β) (g : β → α) (x : α) : β :=
  if x ∈ region f g then f x else invFun g x

-- В левой части номер слоя имеет форму n+1, поэтому раскрывается вторая ветвь.
-- После её вычисления обе стороны равенства совпадают; это проверяет rfl.
example {α β : Type*} (f : α → β) (g : β → α) (n : ℕ) :
    layer f g (n + 1) = g '' (f '' layer f g n) := rfl

example {α β : Type*} [Nonempty β] (f : α → β) (g : β → α)
    {x : α} (hx : x ∈ region f g) : candidate f g x = f x := by
  -- Дано hx, которое подтверждает условие if. simp [candidate, hx]
  -- раскрывает определение, выбирает ветвь then и оставляет равенство f x = f x.
  simp [candidate, hx]

/- 1. initial_layer
Дано:
  {α β : Type*} (f : α → β) (g : β → α) {x : α} (hx : x ∉ g '' univ)
Докажи:
  x ∈ region f g

-/
-- Моё прочтение:
--  Пусть f функция из α в β, а g - из β в α
--  Если значение типа α не принадлежит образу g на множестве всех возможных значений α, то x принадлежит объединению семейства множеств рекурсивно заданных множеств, где первое множество - дополнение к образу g: β -> α на множестве всех значений β, а каждое последующее является образом g образа f на предыдущем элементе семейства.
-- Здесь напиши theorem initial_layer и доказательство.
#reduce Set.ext_iff

theorem mem_region_exists
  {α β}
  (f: α -> β)
  (g: β -> α)
  {x: α}:
  x ∈ region f g <-> ∃ i, x ∈ layer f g i := by
  constructor
  intro h
  unfold region at h
  simp only [mem_iUnion] at h
  exact h
  intro h
  obtain ⟨i, h⟩ := h
  unfold region
  simp only [mem_iUnion]
  use i

theorem on_ith_layer
  {α β : Type*}
  (f : α → β)
  (g : β → α)
  {x : α}
  (i : ℕ)
  (h : x ∉ layer f g i) :
  (match i with
    | 0     => ∃ y : β, x = g y
    | n + 1 => ∀ y : β, y ∈ f '' layer f g n → x ≠ g y) := by
    unfold layer
    cases i with
    | zero =>
      simp_all
      unfold layer at h
      simp only [image_univ, Set.mem_sdiff, mem_range, mem_univ, true_and, not_exists] at h
      by_contra!
      simp_all
      obtain ⟨y, h⟩ := h
      specialize this y
      absurd this
      exact h.symm

    | succ n =>
      simp_all
      change x ∉ g '' (f '' layer f g n) at h
      intro x'
      unfold layer at h
      by_contra! hc
      simp_all
      obtain ⟨hc1, hc2⟩ := hc

      specialize h x'
      specialize h hc1
      simp at h



theorem initial_layer
  (α β: Type*)
  (f : α -> β)
  (g : β -> α)
  {x : α}
  (hx : x ∉ g '' univ)
  :x ∈ region f g := by
  simp only [mem_region_exists]
  by_contra! hc
  specialize hc 0
  have := on_ith_layer f g 0 hc
  simp at this
  unfold layer at *
  simp only [image_univ, Set.mem_sdiff, mem_range, mem_univ, true_and, not_exists] at *
  contradiction

-- ход решения: если x не принадлежит образу g на всех возможных значениях β, то оно принадлежит его дополнению, т.е. первому множеству региона


/- 2. region_forward
Дано:
  {α β : Type*} (f : α → β) (g : β → α) {x : α} (hx : x ∈ region f g)
Докажи:
  g (f x) ∈ region f g

-/
-- Моё прочтение:
-- Здесь напиши theorem region_forward и доказательство.

theorem region_forward
  {α β: Type*}
  {x : α}
  (f: α -> β)
  (g: β -> α )
  (hx: x ∈ region f g) :
  g (f x) ∈ region f g := by
  simp only [mem_region_exists] at hx
  simp only [mem_region_exists]
  obtain ⟨i, hx⟩ := hx
  apply Exists.intro (i + 1)
  by_contra! hc
  set a := g (f x) with ha
  have h := @on_ith_layer α β f g a (i + 1) hc
  simp at h
  specialize h x hx
  contradiction




/- 3. outside_has_preimage
Дано:
  {α β : Type*} (f : α → β) (g : β → α) {x : α} (hx : x ∉ region f g)
Докажи:
  ∃ y, g y = x

-/
-- Моё прочтение: у 0го слоя есть прообраз
-- Здесь напиши theorem outside_has_preimage и доказательство.

theorem outside_has_preimage
  {α β : Type*} (f : α → β) (g : β → α) {x : α} (hx : x ∉ region f g) :
  ∃ y, g y = x := by
  --set pg := g '' univ with hpg
  simp only [region, mem_iUnion, not_exists] at *
  replace hx := on_ith_layer f g 0 (hx 0)
  simp at hx
  simp only [eq_comm]
  exact hx

  -- unfold region at hx
  -- unfold layer at hx
  -- simp only [mem_iUnion, not_exists] at hx
  -- specialize hx 0
  -- simp only [image_univ, Set.mem_sdiff, mem_range, mem_univ, true_and, not_exists] at *
  -- by_contra! hc
  -- absurd hx hc
  -- simp only [not_false_eq_true]


/- 4. outside_right_inverse
Дано:
  {α β : Type*} [Nonempty β] (f : α → β) (g : β → α) {x : α} (hx : x ∉ region f g)
Докажи:
  g (invFun g x) = x

-/
-- Моё прочтение:
-- Здесь напиши theorem outside_right_inverse и доказательство.

theorem outside_right_inverse
  {α β : Type*} [Nonempty β]
  (f : α → β)
  (g : β → α)
  {x : α}
  (hx : x ∉ region f g):
  g (invFun g x) = x := by
  set c := candidate f g x with h
  unfold candidate at h
  rw [ite_eq_right hx] at h
  have hp := @outside_has_preimage α β f g x hx
  simp [h.symm]
  have y := choose_spec hp
  rw [y.symm]
  simp_all
  unfold invFun
  simp_all only [↓reduceDIte]

/- По памяти: Нарисуй один переход x ↦ f x ↦ g (f x). Почему точка вне region обязательно лежит в образе g? -/

end

end DrillLean.C04_3_SchroederBernstein.Lesson073
