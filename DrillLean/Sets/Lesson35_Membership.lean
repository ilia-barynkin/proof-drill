import Mathlib

set_option autoImplicit false

open Set Function

namespace DrillLean.Sets.Lesson35

variable {α β γ I : Type*}

/-!
Урок 35. Принадлежность и включение

Цель: переводить принадлежность в условие, а включение — в функцию на доказательствах.
Перед началом: intro, exact, ∀, →, ∧; предыдущие уроки матанализа не требуются.

Set α — тип множеств элементов α. Определение s : Set α задаёт предикат.
Для s = {x | P x} выражение x ∈ s сводится к P x.
s ⊆ t разворачивается в ∀ ⦃x⦄, x ∈ s → x ∈ t.
У аргумента x фигурные скобки: при использовании h : s ⊆ t обычно достаточно
h hx; при доказательстве включения всё равно пишем intro x hx.
Ввод: ∈ — \in, ⊆ — \sub, ∩ — \cap, ∪ — \cup.
Для просмотра раскрытия подходят change и simp only; change не выполняет
алгебру, а меняет запись на определительно равную.

Пояснения и рисунки: README.md. Сводка лемм: Cheatsheet.md.

Сначала пройди примеры по строкам. В заданиях напиши краткий комментарий
со своим прочтением утверждения, затем сигнатуру theorem и доказательство.
Имена заданий локальны для этого namespace. Все параметры и условия
перечислены в задании; α, β, γ, I — произвольные типы, если не сказано иначе.
-/

-- Опорные имена: наведи курсор и прочитай тип, включая неявные аргументы.
#check' Set.mem_setOf_eq
#check' Set.subset_def
#check' Set.mem_inter_iff
#check' Set.Subset.trans
#check' Set.inter_subset_left

-- mem_setOf_eq :         (x ∈ {y | p y}) = p x
-- subset_def :           (s ⊆ t) = ∀ x ∈ s, x ∈ t
-- mem_inter_iff          (x : α) (a b : Set α) : x ∈ a ∩ b ↔ x ∈ a ∧ x ∈ b
-- Subset.trans           (ab : a ⊆ b) (bc : b ⊆ c) : a ⊆ c
-- inter_subset_left :    s ∩ t ⊆ s

-- Пример 1: condition — доказательство, а не булево значение.
example (n : ℕ) (hn : n ∈ {k : ℕ | 8 ≤ k}) : 8 ≤ n := by
  change 8 ≤ n at hn
  exact hn

-- Пример 2: включение применяется к свидетельству принадлежности.
example (s t : Set α) (h : s ⊆ t) (x : α) (hx : x ∈ s ∩ t) : x ∈ t := by
  exact h hx.1

-- Пример 3: общая форма своего theorem; параметры нужно указать явно.
example (s : Set α) : s ⊆ s := by
  intro x hx
  exact hx

/- 1. threshold_inclusion

Дано:
  (a b : ℕ) (hab : a ≤ b)
Докажи:
  {n : ℕ | b ≤ n} ⊆ {n : ℕ | a ≤ n}

-/
-- Моё прочтение:
-- Здесь напиши theorem threshold_inclusion с собственными параметрами и доказательством.

theorem threshold_inclusion
  (a b : ℕ)
  (hab : a ≤ b):
  {n : ℕ | b ≤ n} ⊆ {n : ℕ | a ≤ n} := by
  intro n hnb
  --have _ := mem_ofPred_eq
  change b ≤ n at hnb
  change a ≤ n
  linarith

/- 2. subset_chain

Дано:
  (s t u : Set α) (hst : s ⊆ t) (htu : t ⊆ u)
Докажи:
  s ⊆ u
Два доказательства: сначала через intro, затем через одну опорную лемму.
-/
-- Моё прочтение:
-- Здесь напиши theorem subset_chain с собственными параметрами и доказательством.

theorem subset_chain
  (s t u : Set α)
  (hst : s ⊆ t)
  (htu : t ⊆ u) :
  s ⊆ u := by
  exact hst.trans htu

theorem subset_chain_mem
  (s t u : Set α)
  (hst : s ⊆ t)
  (htu : t ⊆ u) :
  s ⊆ u := by
  intro x hxs
  simp_all only [subset_def]

/- 3. inter_left

Дано:
  (s t : Set α)
Докажи:
  s ∩ t ⊆ s
После доказательства по принадлежности повтори через опорную лемму.
-/
-- Моё прочтение:
-- Здесь напиши theorem inter_left с собственными параметрами и доказательством.
theorem inter_left_membership
  (s t : Set α) :
  s ∩ t ⊆ s := by
  intro x hst
  obtain ⟨l, r⟩ := hst
  exact l

-- or

theorem inter_left
  (s t : Set α) :
  s ∩ t ⊆ s := by
  intro x hst
  exact ((mem_inter_iff x s t).mp hst).1


/- 4. predicate_transport

Дано:
  (P Q R : α → Prop) (hPQ : ∀ x, P x → Q x) (hQR : ∀ x, Q x → R x)
Докажи:
  {x | P x} ⊆ {x | R x}

-/
-- Моё прочтение:
-- Здесь напиши theorem predicate_transport с собственными параметрами и доказательством.

theorem predicate_transport
  (P Q R : α -> Prop)
  (hPQ : ∀ x, P x -> Q x)
  (hQR : ∀ x, Q x -> R x) :
  {x | P x} ⊆ {x | R x} := by
  intro x hPx
  apply (Set.mem_ofPred).mpr -- это не работает
  replace hPx := ((Set.mem_ofPred).mp hPx)
  replace hPQ := (hPQ x) hPx
  replace hQR := (hQR x) hPQ
  change R x
  exact hQR

/- Проверка по памяти (закрой опорные имена и примеры).
1. Каков тип h hx, если h : s ⊆ t и hx : x ∈ s?
    x ∈ t : Prop
2. Запиши subset_def по памяти.
  s ⊆ t <-> ∀ x ∈ s, x ∈ t
3. Чем Set α отличается от α?
  Set α - это тип множества элементов α, а α - тип элементов этого множества
-/
end DrillLean.Sets.Lesson35
