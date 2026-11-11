import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.NumberTheory.Lesson75

/-!
Урок 75. Свои натуральные числа: определения и законы

Цель: увидеть, какие равенства вычисляются, а какие требуют индукции.
Предпосылки: №74; конструкторы zero/succ. Новое: inductive, cases, induction.
U.add рекурсивна по второму аргументу. Поэтому add n zero вычисляется сразу,
а add zero n — теорема. Готовые add_zero_left, add_succ_left и add_comm доступны.
Здесь цель — структурная индукция; автоматизация арифметики ℕ не знает U.

Источник: Mathematics in Lean, разделы 5.2, 5.4.
Разбор и рисунки: README.md; точные леммы: Cheatsheet.md.
Прочитай примеры, затем сам напиши сигнатуры theorem и доказательства.
-/

#check Nat.succ_ne_zero
#check Nat.succ.inj
#check Nat.rec

inductive U where
  | zero : U
  | succ : U → U
namespace U
def add : U → U → U
  | x, zero => x
  | x, succ y => succ (add x y)
def mul : U → U → U
  | _, zero => zero
  | x, succ y => add (mul x y) x
theorem add_zero_left (n : U) : add zero n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [add, ih]
theorem add_succ_left (m n : U) : add (succ m) n = succ (add m n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [add, ih]
theorem add_comm (m n : U) : add m n = add n m := by
  induction n with
  | zero => exact (add_zero_left m).symm
  | succ n ih => simp [add, add_succ_left, ih]
end U
-- Сопоставь рекурсивное доказательство с тактикой induction.
example : ∀ n : U, U.add U.zero n = n
  | .zero => rfl
  | .succ n => by simp [U.add, U.add_zero_left n]

/- 1. own_add_assoc
Дано:
  (a b c : U)
Докажи:
  U.add (U.add a b) c = U.add a (U.add b c)

-/
-- Моё прочтение:
-- Здесь напиши theorem own_add_assoc с собственными параметрами и доказательством.

/- 2. own_zero_mul
Дано:
  (n : U)
Докажи:
  U.mul U.zero n = U.zero

-/
-- Моё прочтение:
-- Здесь напиши theorem own_zero_mul с собственными параметрами и доказательством.

/- 3. own_mul_add
Дано:
  (a b c : U)
Докажи:
  U.mul a (U.add b c) = U.add (U.mul a b) (U.mul a c)
Можно использовать own_add_assoc.
-/
-- Моё прочтение:
-- Здесь напиши theorem own_mul_add с собственными параметрами и доказательством.

/- 4. own_mul_comm
Дано:
  (a b : U)
Докажи:
  U.mul a b = U.mul b a
Синтез. При необходимости сформулируй и докажи локальную лемму для succ слева.
-/
-- Моё прочтение:
-- Здесь напиши theorem own_mul_comm с собственными параметрами и доказательством.

/- Проверка по памяти: Какой аргумент уменьшается в add? Воспроизведи own_add_assoc без просмотра. -/

end DrillLean.NumberTheory.Lesson75
