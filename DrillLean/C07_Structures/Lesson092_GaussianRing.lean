import Mathlib

set_option autoImplicit false

namespace DrillLean.C07_Structures.Lesson092

/-!
Урок 92. Гауссовы целые: собственное кольцо

Цель: связать координатные операции с абстрактным интерфейсом CommRing.
Предпосылки: №89, №91, тождества с целыми числами.

Объект GI хранит две целые координаты re и im и моделирует a+b*i при i² = −1.
Из этого правила умножение координат получается как
(a+b*i)(c+d*i) = (a*c-b*d)+(a*d+b*c)*i. В обоих полях используются ℤ.

Экземпляры Zero, One, Add, Neg и Mul задают конкретные операции, но ещё
не подтверждают законы кольца. Следующий CommRing GI добавляет доказательства
ассоциативности, коммутативности, распределительности и остальных нужных законов.
Именно после этого общие кольцевые теоремы и тактика ring применимы к GI.

Леммы с @[simp] объясняют, как вычислить координату результата операции.
При доказательстве равенства GI тактика ext создаёт две координатные цели;
simp раскрывает операции через эти леммы, а ring проверяет целочисленные тождества.
energy возвращает сумму квадратов координат типа ℤ, а conjugate меняет
знак мнимой координаты. Полный экземпляр кольца ниже уже дан для чтения.

В комментариях знак ⊢ обозначает текущую цель; имена с типами показывают,
какие объекты и доказательства уже доступны.
Источник: Mathematics in Lean. Разбор и рисунки: README.md; опорные леммы: Cheatsheet.md.
В заданиях самостоятельно запиши сигнатуры theorem и доказательства.
-/

-- Каждый GI хранит re : ℤ и im : ℤ. Правило ext сравнивает обе координаты.
@[ext] structure GI where
  re : ℤ
  im : ℤ
namespace GI
-- Здесь регистрируются значения 0=(0,0), 1=(1,0), покоординатное
-- сложение и отрицание, затем умножение по формуле i² = −1.
instance : Zero GI := ⟨⟨0, 0⟩⟩
instance : One GI := ⟨⟨1, 0⟩⟩
instance : Add GI := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg GI := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Mul GI := ⟨fun z w => ⟨z.re*w.re-z.im*w.im, z.re*w.im+z.im*w.re⟩⟩
-- Следующие леммы вычисляют проекции операций. Во всех них rfl
-- достаточно, поскольку координаты уже заданы соответствующими определениями.
-- Атрибут simp разрешает использовать эти равенства при упрощении.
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
-- Поля nsmul и zsmul задают повторное сложение для натурального и целого
-- числа повторений через готовые рекурсивные функции. Остальные поля ниже —
-- доказательства законов. intros вводит произвольные аргументы закона; ext
-- сводит равенство GI к полям; simp вычисляет операции на полях.
-- Для законов с перестановкой или раскрытием произведений ring завершает
-- оставшиеся тождества в ℤ. Законы нуля, единицы и отрицания закрывает simp.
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

-- Сопряжение сохраняет re и заменяет im на -im; возвращается новый GI.
def conjugate (z : GI) : GI := ⟨z.re, -z.im⟩
-- energy : GI → ℤ вычисляет сумму квадратов.
-- Неотрицательность является свойством этой функции, а не частью её типа.
def energy (z : GI) : ℤ := z.re^2 + z.im^2
end GI
-- При доказательствах z.re = w.re и z.im = w.im заключает z = w.
#check GI.ext
-- Общий закон a*(b+c) = a*b+a*c. Требуемый экземпляр распределительности
-- для GI теперь находится через зарегистрированный CommRing GI.
#check mul_add
-- Доказывает 0 ≤ a^2 в подходящем упорядоченном типе, в частности в ℤ.
-- Это источник неотрицательности каждого слагаемого energy.
#check sq_nonneg
-- Цель — кольцевое тождество z*(1+1) = z+z.
-- ring использует CommRing GI и нормализует обе стороны к одной форме;
-- ручное обращение к координатам на этом уровне уже не требуется.
example (z : GI) : z * (1 + 1) = z + z := by ring
-- Требуется свойство целого числа z.energy. unfold раскрывает energy,
-- и цель становится 0 ≤ z.re^2 + z.im^2. positivity подтверждает
-- неотрицательность двух квадратов и сохраняет её при сложении.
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

end DrillLean.C07_Structures.Lesson092
