import Mathlib

set_option autoImplicit false

namespace DrillLean.Structures.Lesson89

/-!
Урок 89. Гауссовы целые: собственное кольцо
Источник: Mathematics in Lean, §7.3.
https://leanprover-community.github.io/mathematics_in_lean/C07_Structures.html

Цель: увидеть, как координатная модель получает весь интерфейс CommRing.
Математика: i² = −1, (a+bi)(c+di) = (ac−bd)+(ad+bc)i; N(a+bi)=a²+b².
Lean: уроки 86 и 88. re и im — целые, не вещественные координаты.
@[simp] регистрирует вычисления проекций; ext; simp; ring раскрывает архитектуру доказательства.
nsmulRec и zsmulRec — готовые рекурсивные повторные сложения, подробнее №94.
Полный экземпляр кольца дан как разобранный пример. Задания восстанавливают
свойства конкретной модели; копировать весь экземпляр по памяти не требуется.

Сначала выполни примеры. Для каждого задания напиши своё прочтение условия,
затем собственную сигнатуру и доказательство/определение. Все условия указаны явно.
Автоматизация разрешена; не подменяй требуемую конструкцию другой с тем же типом.
Файлы независимы: незаконченные задания предыдущего урока не нужны для импорта.
-/

@[ext] structure GI where
  re : ℤ
  im : ℤ
namespace GI
instance : Zero GI := ⟨⟨0, 0⟩⟩
instance : One GI := ⟨⟨1, 0⟩⟩
instance : Add GI := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg GI := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Mul GI := ⟨fun z w => ⟨z.re*w.re-z.im*w.im, z.re*w.im+z.im*w.re⟩⟩
@[simp] theorem re_zero : (0 : GI).re = 0 := rfl
@[simp] theorem im_zero : (0 : GI).im = 0 := rfl
@[simp] theorem re_one : (1 : GI).re = 1 := rfl
@[simp] theorem im_one : (1 : GI).im = 0 := rfl
@[simp] theorem re_add (z w : GI) : (z+w).re = z.re+w.re := rfl
@[simp] theorem im_add (z w : GI) : (z+w).im = z.im+w.im := rfl
@[simp] theorem re_neg (z : GI) : (-z).re = -z.re := rfl
@[simp] theorem im_neg (z : GI) : (-z).im = -z.im := rfl
@[simp] theorem re_mul (z w : GI) : (z*w).re = z.re*w.re-z.im*w.im := rfl
@[simp] theorem im_mul (z w : GI) : (z*w).im = z.re*w.im+z.im*w.re := rfl

-- Разобранная конструкция: каждый закон кольца сводится к двум целым координатам.
instance : CommRing GI where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by intros; ext <;> simp <;> ring
  zero_add := by intros; ext <;> simp
  add_zero := by intros; ext <;> simp
  neg_add_cancel := by intros; ext <;> simp
  add_comm := by intros; ext <;> simp <;> ring
  mul_assoc := by intros; ext <;> simp <;> ring
  one_mul := by intros; ext <;> simp
  mul_one := by intros; ext <;> simp
  left_distrib := by intros; ext <;> simp <;> ring
  right_distrib := by intros; ext <;> simp <;> ring
  mul_comm := by intros; ext <;> simp <;> ring
  zero_mul := by intros; ext <;> simp
  mul_zero := by intros; ext <;> simp

def conjugate (z : GI) : GI := ⟨z.re, -z.im⟩
def energy (z : GI) : ℤ := z.re^2 + z.im^2
end GI
#check GI.ext
#check mul_add
#check sq_nonneg
example (z : GI) : z * (1 + 1) = z + z := by ring
example (z : GI) : 0 ≤ z.energy := by
  unfold GI.energy
  positivity

/- 1. imaginary_square
Дано: дополнительных параметров нет.
Докажи: (⟨0, 1⟩ : GI) * ⟨0, 1⟩ = -1

-/
-- Моё прочтение:
-- Здесь напиши theorem imaginary_square с собственной сигнатурой.

/- 2. conjugate_twice
Дано: (z : GI)
Докажи: z.conjugate.conjugate = z

-/
-- Моё прочтение:
-- Здесь напиши theorem conjugate_twice с собственной сигнатурой.

/- 3. energy_product
Дано: (z w : GI)
Докажи: (z * w).energy = z.energy * w.energy

-/
-- Моё прочтение:
-- Здесь напиши theorem energy_product с собственной сигнатурой.

/- 4. energy_zero
Дано: (z : GI)
Докажи: z.energy = 0 ↔ z = 0

-/
-- Моё прочтение:
-- Здесь напиши theorem energy_zero с собственной сигнатурой.

/- Проверка по памяти. Восстанови формулу умножения без Lean. Где именно используется i² = −1? Почему наличие Mul GI само по себе ещё не даёт ring? -/

end DrillLean.Structures.Lesson89
