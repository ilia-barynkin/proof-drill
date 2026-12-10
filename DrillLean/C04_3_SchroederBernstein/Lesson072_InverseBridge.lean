import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.C04_3_SchroederBernstein.Lesson072

/-!
Урок 72. Обратные функции и формулировка Кантора–Бернштейна
Источник: Mathematics in Lean, 4.3 The Schröder–Bernstein theorem.

Предпосылки: включение, образ, объединение; Injective, Surjective,
LeftInverse (№61–62,64,69–70 можно читать как мост, решение не предполагается).

Пусть α и β — типы, f : α → β и g : β → α — функции в противоположных
направлениях. Injective f утверждает, что равные значения f имеют равные
аргументы. Surjective f утверждает, что каждый элемент β достигается.
Bijective f объединяет эти два свойства. Теорема Кантора–Бернштейна
из инъективности f и g получает существование некоторой биекции α → β.
Она не утверждает сюръективность самих f или g.

Function.invFun — определение выбранной обратной функции.
Для g : β → α выражение invFun g имеет тип α → β.
Если у x : α есть прообраз под g, оно выбирает один такой прообраз.
Если прообраза нет, всё равно нужно вернуть элемент β; для этого
предполагается [Nonempty β]. Это свойство непустоты типа, а не
доказательство сюръективности g и не конкретный элемент, заданный в условии.
Конструкция использует классический выбор, поэтому от неё не требуется
вычислимый алгоритм поиска прообраза; ниже открыт noncomputable section.

Есть два разных равенства, которые можно ожидать от обратной функции.
В invFun g (g y) = y сначала применяется g к y : β, а потом invFun g.
Инъективность g гарантирует, что выбранный прообраз g y совпадает с y.
В g (invFun g x) = x сначала берётся x : α и ищется его прообраз.
Для этого равенства достаточно существования прообраза именно x;
без него соглашение о значении по умолчанию не обеспечивает равенства.
Первые два примера отдельно показывают соответствующие условия.

В этом уроке допускается применение готовой теоремы о существовании
биекции. Уроки 73–74 посвящены самостоятельной реконструкции доказательства.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

-- invFun — функция, возвращающая выбранное обратное отображение.
-- Условие Nonempty относится к исходному типу той функции, которую обращают.
#check' Function.invFun
-- invFun_eq принимает h : ∃ y, g y = x и доказывает g (invFun g x) = x.
-- Инъективности в этой сигнатуре нет: любой выбранный прообраз имеет нужный образ.
#check' Function.invFun_eq
-- leftInverse_invFun получает Injective g и даёт LeftInverse (invFun g) g.
-- По определению это утверждение ∀ y, invFun g (g y) = y.
#check' Function.leftInverse_invFun
-- schroeder_bernstein — теорема: из двух инъективностей получается
-- ∃ h : α → β, Bijective h. Свидетелем существования будет функция h,
-- а второй частью доказательства — подтверждение её биективности.
#check' Function.Embedding.schroeder_bernstein

noncomputable section
open Classical

-- hg подтверждает инъективность g. leftInverse_invFun hg даёт свойство
-- левой обратной для всех y; передав конкретный y, получаем ровно цель.
example {α β : Type*} [Nonempty β] {g : β → α} (hg : Injective g) (y : β) :
    invFun g (g y) = y := leftInverse_invFun hg y

-- range g — множество значений g. Принадлежность hx по определению
-- утверждает ∃ y, g y = x, то есть имеет нужный для invFun_eq тип.
-- Применение invFun_eq hx возвращает доказательство требуемого равенства.
example {α β : Type*} [Nonempty β] (g : β → α) (x : α) (hx : x ∈ range g) :
    g (invFun g x) = x := invFun_eq hx

example : Injective (fun n : ℕ => n + 1) := by
  -- По определению инъективности рассматриваем m, n и равенство их образов.
  intro m n h
  -- Доступны m n : ℕ и h о значениях функции. Цель: m = n.
  -- change раскрывает применение лямбда-функции в типе h.
  change m + 1 = n + 1 at h
  -- Равенство m+1 = n+1 влечёт m=n в арифметике натуральных.
  -- omega проверяет этот арифметический вывод по данному h.
  omega

/- 1. inverse_injective
Дано:
  {α β : Type*} (f : α → β) (g : β → α) (h : LeftInverse g f)
Докажи:
  Injective f

-/
-- Моё прочтение: если функция является левой обратной к другой, она инъективна
-- Здесь напиши theorem inverse_injective и доказательство.

theorem inverse_injective
  {α β : Type*}
  (f : α → β)
  (g : β → α)
  (h : LeftInverse g f) : Injective f := by
  unfold Injective
  unfold LeftInverse at h
  intro a1 a2 ha
  have hg2 := h a2
  have hg1 := h a1
  rw [ha] at hg1
  rw [hg2.symm, hg1.symm]

/- 2. inverse_on_image
Дано:
  {α β : Type*} [Nonempty β] (g : β → α) {x : α} (hx : x ∈ g '' univ)
Докажи:
  g (invFun g x) = x

-/
-- Моё прочтение: если чото обладает свойством, то оно обладает свойством, я ебал эти choose
-- Здесь напиши theorem inverse_on_image и доказательство.

open Classical

theorem inverse_on_image
  {α β : Type*}
  [Nonempty β]
  (g : β → α)
  {x : α}
  (hx : x ∈ g '' univ) :
  g (invFun g x) = x := by
  unfold invFun
  unfold image at hx
  unfold univ at hx
  dsimp at hx
  obtain ⟨b, ⟨ha, hg⟩⟩ := hx
  split
  rename_i h
  exact h.choose_spec
  rename_i h
  unfold Classical.arbitrary
  rename_i inst
  simp only [not_exists] at h
  specialize h b
  absurd hg
  exact h

/- 3. successor_not_surjective
Дано:
  (нет дополнительных параметров)
Докажи:
  ¬ Surjective (fun n : ℕ => n + 1)
Контрпример: инъекция не обязана быть биекцией даже из ℕ в ℕ.
-/
-- Моё прочтение:
-- Здесь напиши theorem successor_not_surjective и доказательство.
theorem successor_not_surjective : ¬ Surjective (fun n : ℕ => n + 1) := by
  unfold Surjective
  intro h
  dsimp at h
  replace h := h 0
  obtain ⟨a, h⟩ := h
  omega

/- 4. bernstein_application
Дано:
  {α β : Type*} {f : α → β} {g : β → α} (hf : Injective f) (hg : Injective g)
Докажи:
  ∃ h : α → β, Bijective h
Здесь вызов библиотечной теоремы разрешён; в №74 финальная задача — другое учебное требование.
-/
-- Моё прочтение:
-- Здесь напиши theorem bernstein_application и доказательство.

theorem bernstein_application
  {α β : Type*}
  {f : α → β}
  {g : β → α}
  (hf : Injective f)
  (hg : Injective g) :
  ∃ z : α → β, Bijective z := by
  apply Function.Embedding.schroeder_bernstein
  exact hf
  exact hg

/- По памяти: Чем g (invFun g x) = x отличается от invFun g (g y) = y? Где нужна инъективность? -/

end

end DrillLean.C04_3_SchroederBernstein.Lesson072
