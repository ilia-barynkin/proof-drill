import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.C06_Discrete.Lesson082

/-!
Урок 82. Конечные конструкции и индукция по набору

Цель: читать тип результата каждой конструкции Finset и связывать его
с условием принадлежности. Предпосылки: №81, суммы и произведения.

Для s : Finset α объект s.powerset имеет тип Finset (Finset α): его элементами
являются конечные подмножества s. Если f : α → Finset β, то s.biUnion f
объединяет наборы f a при a ∈ s. Принадлежность объединению требует
найти хотя бы один подходящий индекс a и подтвердить принадлежность f a.

Индукция по Finset состоит из пустого набора и добавления нового элемента a
к меньшему s. Условие a ∉ s важно: вставка уже имеющегося элемента
не увеличивает набор. Гипотеза индукции утверждает требуемое свойство для s.

Для упорядоченного типа α минимальный элемент пустого набора не существует.
Функции min и max поэтому возвращают расширенные типы с дополнительным
верхним или нижним значением. Функции min' и max' принимают доказательство
s.Nonempty и возвращают значение самого α.

Утверждение s.Nonempty означает существование x ∈ s. Из доказательства h
Classical.choose h извлекает выбранный элемент. Отдельное доказательство
Classical.choose_spec h подтверждает его принадлежность именно s.


Источник: Mathematics in Lean. Разбор и рисунки: README.md; опорные леммы: Cheatsheet.md.
В заданиях самостоятельно запиши сигнатуры theorem и доказательства.
-/

#check' Finset.induction_on
-- Принимает доказательство для ∅ и шаг для insert a s при a ∉ s
-- и уже доказанном свойстве s. Затем получает свойство любого заданного Finset.
#check' Finset.prod_insert
-- При ha : a ∉ s даёт произведение по insert a s как f a,
-- умноженное на произведение по s. Условие ha исключает повторный подсчёт элемента.
#check' Finset.mem_powerset
-- t ∈ s.powerset ↔ t ⊆ s. Левая часть говорит о принадлежности
-- набора t набору подмножеств; правая — о включении элементов t в s.
#check' Finset.mem_biUnion
-- b ∈ s.biUnion f ↔ ∃ a ∈ s, b ∈ f a.
-- В свидетельстве существования выбирается индекс a, а не сам элемент b.
#check' Finset.min
-- s.min : WithTop α. Тип WithTop α содержит значения α и дополнительное
-- верхнее значение, используемое для пустого набора.
#check' Finset.min'
-- s.min' h : α при h : s.Nonempty. Доказанная непустота позволяет
-- получить минимум внутри исходного типа.
#check' Finset.max
-- s.max : WithBot α. Дополнительное нижнее значение соответствует
-- пустому набору; для непустого возвращается поднятый в этот тип максимум.
#check' Finset.max'
-- s.max' h : α при h : s.Nonempty; непустота исключает случай без максимума.
#check' Finset.inf
-- s.inf f объединяет значения f через операцию нижней грани.
-- Нужны соответствующий порядок и верхний элемент для пустого набора.
#check' Finset.sup
-- s.sup f объединяет значения f через операцию верхней грани.
-- Нужен нижний элемент для пустого набора; в ℕ это 0.
#check' Finset.fold
-- s.fold op b f сворачивает значения f a по a ∈ s с начальным b.
-- Экземпляры Std.Commutative op и Std.Associative op подтверждают, что результат
-- не зависит от порядка и расстановки скобок.
#check' Finset.mem_toList
-- a ∈ s.toList ↔ a ∈ s. Переход к списку сохраняет принадлежность,
-- но конкретный порядок элементов этой эквивалентностью не задаётся.
#check' Finset.mem_insert

--#check forall_*

-- Цель — именно эквивалентность из mem_powerset для этих s и t.
-- Готовая теорема имеет ожидаемый тип и используется без дополнительных шагов.
example (s t : Finset ℕ) : t ∈ s.powerset ↔ t ⊆ s := Finset.mem_powerset
-- Дано h : s.Nonempty, то есть доказательство ∃ x, x ∈ s.
-- В цели уже указан выбранный элемент Classical.choose h.
-- Теорема choose_spec относится к тому же h и доказывает его требуемое свойство.
example (s : Finset ℕ) (h : s.Nonempty) : Classical.choose h ∈ s :=
  Classical.choose_spec h
-- range 4 содержит 0,1,2,3; функция i ↦ i^2 даёт 0,1,4,9.
-- Операция fold здесь складывает их с начальным 0.
-- decide вычисляет результат 14 и подтверждает равенство; законы сложения
-- для fold Lean находит как готовые экземпляры.
example : (Finset.range 4).fold (fun x y : ℕ => x+y) 0 (fun i => i^2) = 14 := by decide
-- fold требует ассоциативности и коммутативности; сумма не зависит от порядка.

-- mil
#check Finset.induction

example
  {α : Type*}
  [DecidableEq α]
  (f : α → ℕ)
  (s : Finset α)
  (h : ∀ x ∈ s, f x ≠ 0)
:
  ∏ x ∈ s, f x ≠ 0
:= by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s anins ih =>
    rw [prod_insert anins]
    apply mul_ne_zero
    · apply h; apply mem_insert_self
    apply ih
    intros x xs
    exact h x (mem_insert_of_mem xs)
-- /mil

--Докажи через Finset.induction_on.
theorem nonzero_product
  {α : Type*}
  [DecidableEq α]
  (s : Finset α)
  (f : α→ℕ)
  (h : ∀ x ∈ s, f x ≠ 0)
:
  (∏ x ∈ s, f x) ≠ 0
:= by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ha =>
    rw [prod_insert has]
    rw [forall_mem_insert] at h
    obtain ⟨hl, hr⟩ := h
    specialize ha hr
    exact Nat.mul_ne_zero hl ha


theorem minimum_is_lower
  (s : Finset ℕ) (h : s.Nonempty) {x : ℕ} (hx : x∈s)
:
  s.min' h ≤ x
:= by
  set m := Finset.min' s h with hm
  obtain ⟨hms, hbs⟩ := (Finset.min'_eq_iff s h m).mp (hm.symm)
  specialize hbs x hx
  exact hbs

theorem union_witness
  {α β : Type*}
  [DecidableEq β]
  (s : Finset α)
  (f : α→Finset β)
  (y : β)
:
  y ∈ s.biUnion f ↔ ∃ x ∈ s, y ∈ f x
:= by
  rw [mem_biUnion]

theorem finite_bound
  (s : Finset ℕ)
:
  ∃ n : ℕ, ∀ x ∈ s, x < n
:= by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ha =>
  obtain ⟨n, ha⟩ := ha
  apply Exists.intro (n + a + 1)
  rw [forall_mem_insert]
  have : a < n + a + 1 := by linarith
  simp [this]
  intro x hx
  specialize ha x hx
  linarith



/- Проверка по памяти: Почему нужен ha:a∉s в шаге insert? Что можно выбрать из пустого набора? -/

end DrillLean.C06_Discrete.Lesson082
