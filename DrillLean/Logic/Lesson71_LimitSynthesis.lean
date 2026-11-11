import Mathlib

set_option autoImplicit false

namespace DrillLean.Logic.Lesson71

/-!
Урок 71. Произведение и единственность предела

Цель: Собрать теорию пределов из ограниченности хвоста, малого множителя и разделения разных пределов.
Перед началом: Lesson70 решён; оценка модуля суммы, произведения и положительных дробей.
Источник: Mathematics in Lean, 3.6 Sequences and Convergence.

Определение Converges здесь повторено в новом namespace для независимости файла.
Скопируй собственные доказанные леммы constant_limit, sum_limit, scalar_limit из Lesson70
или докажи нужные частные случаи заново. В репозитории их решений нет.
Подготовка: для B>0 из |u|<B и |v|<ε/B следует |uv|<ε.
Для общего произведения проверь тождество st-ab=s(t-b)+b(s-a).
Для единственности сравни |a-b| с |s n-a|+|s n-b|. Это математические инструменты, не готовый план Lean.

Сначала разбери примеры в InfoView. Для каждого задания напиши своими словами
утверждение, затем собственную сигнатуру `theorem` и доказательство.
Все параметры и точная цель указаны в контракте. Рутинная автоматизация разрешена,
кроме явно отмеченной тренировки конкретного метода. Пояснения: README.md.
-/

def Converges (s : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n-a| < ε

#check abs_sub_comm
#check abs_pos
#check sub_ne_zero
#check abs_add_le
#check abs_mul
#check max_le

example (u v a : ℝ) : |u-a| ≤ |u-v|+|v-a| := by
  have he : u-a=(u-v)+(v-a) := by ring
  rw [he]
  exact abs_add_le _ _
-- Обобщение индекса из конца §3.6: для выбора N нужен хотя бы один индекс i.
example {α : Type*} [LinearOrder α] (i : α) (a : ℝ) :
    ∀ ε > 0, ∃ N : α, ∀ n ≥ N, |(fun _ : α => a) n-a| < ε := by
  intro ε hε
  exact ⟨i, by intro n hn; simpa using hε⟩

/- 1. bounded_tail
Дано:
  (s : ℕ → ℝ) (a : ℝ) (hs : Converges s a)
Докажи:
  ∃ N : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ n ≥ N, |s n| < B

-/
-- Моё прочтение:
-- Здесь напиши theorem bounded_tail со своими параметрами и доказательством.

/- 2. product_zero_limit
Дано:
  (s t : ℕ → ℝ) (a : ℝ) (hs : Converges s a) (ht : Converges t 0)
Докажи:
  Converges (fun n => s n*t n) 0

-/
-- Моё прочтение:
-- Здесь напиши theorem product_zero_limit со своими параметрами и доказательством.

/- 3. product_limit
Дано:
  (s t : ℕ → ℝ) (a b : ℝ) (hs : Converges s a) (ht : Converges t b)
Докажи:
  Converges (fun n => s n*t n) (a*b)

-/
-- Моё прочтение:
-- Здесь напиши theorem product_limit со своими параметрами и доказательством.

/- 4. unique_limit
Дано:
  (s : ℕ → ℝ) (a b : ℝ) (ha : Converges s a) (hb : Converges s b)
Докажи:
  a=b
Итог всей серии: самостоятельная реконструкция. Разрешено переиспользовать свои предыдущие леммы; готовые фильтровые теоремы не нужны.
-/
-- Моё прочтение:
-- Здесь напиши theorem unique_limit со своими параметрами и доказательством.

/- Проверка по памяти.
Через 1/3/7/14 дней восстанови соответственно bounded_tail / product_zero_limit / product_limit / unique_limit.
Для произвольного линейного типа индекса объясни проблему пустого типа. Запиши, где берётся общий верхний индекс.
-/

end DrillLean.Logic.Lesson71
