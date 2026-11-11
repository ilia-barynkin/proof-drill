import Mathlib

set_option autoImplicit false

namespace DrillLean.Logic.Lesson70

/-!
Урок 70. Предел: порядок кванторов и операции

Цель: Независимо восстановить ε–N-доказательства простых операций с пределами.
Перед началом: Lessons64–69; предел последовательности, модуль, максимум двух натуральных чисел.
Источник: Mathematics in Lean, 3.6 Sequences and Convergence.

`Converges s a` раскрывается в ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n-a| < ε.
N может зависеть от ε; он выбирается раньше произвольного n.
`max N₁ N₂` согласует два хвоста. Для суммы заранее изучи оценку
`|(x+y)-(a+b)| ≤ |x-a|+|y-b|`, для масштаба — `|c*(x-a)|=|c|*|x-a|`.
В задачах требуется работать с этим определением; импорт не требует готовых упражнений.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/

def Converges (s : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n-a| < ε

#check le_max_left
#check le_max_right
#check abs_add_le
#check abs_mul
#check div_pos
#check mul_lt_mul_of_pos_left

example (N M n : ℕ) (h : max N M ≤ n) : N ≤ n ∧ M ≤ n := by
  exact ⟨le_trans (le_max_left N M) h, le_trans (le_max_right N M) h⟩
example (x y a b : ℝ) : |(x+y)-(a+b)| ≤ |x-a|+|y-b| := by
  have he : (x+y)-(a+b) = (x-a)+(y-b) := by ring
  rw [he]
  exact abs_add_le _ _

/- 1. constant_limit
Дано:
  (a : ℝ)
Докажи:
  Converges (fun _ => a) a

-/
-- Моё прочтение:
-- Здесь напиши theorem constant_limit со своими параметрами и доказательством.

/- 2. sum_limit
Дано:
  (s t : ℕ → ℝ) (a b : ℝ) (hs : Converges s a) (ht : Converges t b)
Докажи:
  Converges (fun n => s n+t n) (a+b)

-/
-- Моё прочтение:
-- Здесь напиши theorem sum_limit со своими параметрами и доказательством.

/- 3. scalar_limit
Дано:
  (s : ℕ → ℝ) (a c : ℝ) (hs : Converges s a)
Докажи:
  Converges (fun n => c*s n) (c*a)

-/
-- Моё прочтение:
-- Здесь напиши theorem scalar_limit со своими параметрами и доказательством.

/- 4. eventual_equality_limit
Дано:
  (s t : ℕ → ℝ) (a : ℝ) (K : ℕ) (hK : ∀ n ≥ K, t n=s n) (hs : Converges s a)
Докажи:
  Converges t a
Можно переиспользовать свои доказанные результаты этого урока. Для каждого результата выпиши зависимости выбранного N.
-/
-- Моё прочтение:
-- Здесь напиши theorem eventual_equality_limit со своими параметрами и доказательством.

/- Проверка по памяти.
Запиши определение Converges без просмотра. Какое неверное утверждение получится при перестановке ∃N и ∀ε?
Через три дня восстанови sum_limit, через неделю scalar_limit.
-/

end DrillLean.Logic.Lesson70
