import Mathlib

set_option autoImplicit false

namespace DrillLean.Structures.Lesson90

/-!
Урок 90. Норма и округлённое деление
Источник: Mathematics in Lean, §7.3.
https://leanprover-community.github.io/mathematics_in_lean/C07_Structures.html

Цель: подготовить целочисленные оценки для евклидова деления.
Математика: b>0 ⇒ 0≤a%b<b; центрированный остаток должен лежать около нуля.
В ℤ символ / означает целочисленный частный, не рациональное число.
Lean: linarith, nlinarith, abs_le, Int.emod_nonneg; предыдущий урок о сумме квадратов.
roundedQ и centeredR сдвигают делимое на b/2. Тождество допустимо даже при b=0,
но оценка абсолютной величины требует b>0.
Для нормы далее используем библиотечный GaussianInt = Zsqrtd (-1),
не объявляем его равным собственной GI из №89. Формулы координат совпадают.
Переход между этими двумя типами — отдельная конструкция, здесь он не нужен.

Сначала выполни примеры. Для каждого задания напиши своё прочтение условия,
затем собственную сигнатуру и доказательство/определение. Все условия указаны явно.
Автоматизация разрешена; не подменяй требуемую конструкцию другой с тем же типом.
Файлы независимы: незаконченные задания предыдущего урока не нужны для импорта.
-/

def roundedQ (a b : ℤ) : ℤ := (a + b / 2) / b
def centeredR (a b : ℤ) : ℤ := (a + b / 2) % b - b / 2

#check Int.mul_ediv_add_emod
#check Int.emod_lt_of_pos
#check GaussianInt.norm_nonneg
#check GaussianInt.norm_pos
#check Zsqrtd.norm_mul

example : roundedQ 8 5 = 2 ∧ centeredR 8 5 = -2 := by decide
example (a b : ℤ) : b * roundedQ a b + centeredR a b = a := by
  unfold roundedQ centeredR
  linarith [Int.mul_ediv_add_emod (a + b / 2) b]
example (z : GaussianInt) : z.norm = z.re^2 + z.im^2 := by
  simp [Zsqrtd.norm]
  ring

/- 1. centered_remainder_formula
Дано: (a b : ℤ)
Докажи: centeredR a b = a - b * roundedQ a b

-/
-- Моё прочтение:
-- Здесь напиши theorem centered_remainder_formula с собственной сигнатурой.

/- 2. centered_bound
Дано: (a b : ℤ) (hb : 0 < b)
Докажи: |centeredR a b| ≤ b / 2

-/
-- Моё прочтение:
-- Здесь напиши theorem centered_bound с собственной сигнатурой.

/- 3. positive_norm
Дано: (z : GaussianInt) (hz : z ≠ 0)
Докажи: 0 < z.norm

-/
-- Моё прочтение:
-- Здесь напиши theorem positive_norm с собственной сигнатурой.

/- 4. norm_natural_cast
Дано: (z : GaussianInt)
Докажи: (z.norm.natAbs : ℤ) = z.norm

-/
-- Моё прочтение:
-- Здесь напиши theorem norm_natural_cast с собственной сигнатурой.

/- Проверка по памяти. Закрой примеры: вычисли q,r для a=−8,b=5. Назови точное условие centered_bound. Через два дня повтори №89 energy_zero. -/

end DrillLean.Structures.Lesson90
