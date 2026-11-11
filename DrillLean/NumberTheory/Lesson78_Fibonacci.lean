import Mathlib

set_option autoImplicit false
open BigOperators Finset

namespace DrillLean.NumberTheory.Lesson78

/-!
Урок 78. Фибоначчи: усиленная гипотеза и инвариант

Цель: доказать корректность хвостовой рекурсии и арифметический инвариант.
Предпосылки: №74–75; функции и funext; для блока Бине — ℝ, степени, √5.
fib использует две предыдущие величины. fast.aux хранит пару соседних чисел.
induction n generalizing m оставляет m переменным в гипотезе индукции.
Формула Бине и fib_add подготовлены для чтения; упражнения не требуют
самостоятельно повторять вычисления с квадратными корнями.

Источник: Mathematics in Lean, разделы 5.4.
Разбор и рисунки: README.md; точные леммы: Cheatsheet.md.
Прочитай примеры, затем сам напиши сигнатуры theorem и доказательства.
-/

#check Nat.ne_one_iff_exists_prime_dvd
#check Nat.coprime_add_self_right
#check Nat.Coprime.symm
#check Real.sq_sqrt
#check Nat.strong_induction_on

@[simp] def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem fib_add_two (n : ℕ) : fib (n + 2) = fib n + fib (n + 1) := rfl

example (n : ℕ) : fib (n + 2) = fib n + fib (n + 1) := by rw [fib]

noncomputable section

def phi  : ℝ := (1 + √5) / 2
def phi' : ℝ := (1 - √5) / 2

theorem fib_eq : ∀ n, fib n = (phi^n - phi'^n) / √5
  | 0   => by simp
  | 1   => by unfold fib; grind [phi, phi']
  | n+2 => by unfold fib; simp [fib_eq n, fib_eq (n+1), phi, phi']; grind

end


def fast (n : ℕ) : ℕ := aux n 0 1
where aux
  | 0, x, _ => x
  | n+1, x, y => aux n y (x+y)
theorem fib_add (m n : ℕ) : fib (m + n + 1) = fib m * fib n + fib (m + 1) * fib (n + 1) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    specialize ih (m + 1)
    rw [add_assoc m 1 n, add_comm 1 n] at ih
    simp only [fib_add_two, ih]
    ring


-- Применение альтернативной формулировки существования простого делителя (5.4).
-- Включает n=0: любой простой делит нуль.
example (n : ℕ) : n≠1 ↔ ∃ p : ℕ, p.Prime ∧ p∣n :=
  Nat.ne_one_iff_exists_prime_dvd

/- 1. adjacent_coprime
Дано:
  (n : ℕ)
Докажи:
  Nat.Coprime (fib n) (fib (n+1))

-/
-- Моё прочтение:
-- Здесь напиши theorem adjacent_coprime с собственными параметрами и доказательством.

/- 2. accumulator_invariant
Дано:
  (m n : ℕ)
Докажи:
  fast.aux n (fib m) (fib (m+1)) = fib (n+m)
Здесь generalizing m — цель упражнения.
-/
-- Моё прочтение:
-- Здесь напиши theorem accumulator_invariant с собственными параметрами и доказательством.

/- 3. fast_correct
Дано:
  Дополнительных параметров нет.
Докажи:
  fast = fib
Используй accumulator_invariant; равенство функций.
-/
-- Моё прочтение:
-- Здесь напиши theorem fast_correct с собственными параметрами и доказательством.

/- 4. fibonacci_square_identity
Дано:
  (n : ℕ)
Докажи:
  (fib n)^2+(fib (n+1))^2 = fib (2*n+1)
Синтез: примени подготовленное сложение индексов.
-/
-- Моё прочтение:
-- Здесь напиши theorem fibonacci_square_identity с собственными параметрами и доказательством.

/- Проверка по памяти: Почему фиксированного m в гипотезе недостаточно? Вспомни №73 root_exponent_obstruction и его условия. -/

end DrillLean.NumberTheory.Lesson78
