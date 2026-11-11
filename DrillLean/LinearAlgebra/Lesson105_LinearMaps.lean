import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.LinearAlgebra.Lesson105

/-!
Урок 105. Векторное пространство и линейное отображение
Источник: Mathematics in Lean, C10 §10.1: vector spaces/modules, linear maps/equivalences.
Перед началом: Группы и кольца 98–104; функции и структуры.

`[Field K] [AddCommGroup V] [Module K V]` — векторное пространство.
Скалярное умножение записывается a • v; Module применим и над кольцом/полукольцом.
Поле даёт больше теорем, но базовые законы модуля не требуют деления.
`V →ₗ[K] W` сохраняет сложение и скаляры. Поля `map_add'`, `map_smul'` служат
для построения структуры; `map_add`, `map_smul` — для её использования.
Линейные отображения сами складываются и умножаются на скаляры поточечно;
`g.comp f` и `g ∘ₗ f` имеют одинаковый смысл. `V ≃ₗ[K] W` содержит линейную обратную.
Цель: собрать линейное вычисление и отличить скаляры, векторы и отображения.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check smul_add
#check add_smul
#check LinearMap.lsmul
#check LinearEquiv.ofBijective

variable {K V W U : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
example (a b : K) (v : V) : (a+b) • v = a • v + b • v := add_smul a b v
example (f : V →ₗ[K] W) (a : K) (v : V) : f (a • v) = a • f v := map_smul f a v
example (a : K) : V →ₗ[K] V where
  toFun v := a • v
  map_add' _ _ := smul_add ..
  map_smul' _ _ := smul_comm ..

/- 1. map_linear_combination

Дано и точная цель (включая все дополнительные условия):
  (f : V →ₗ[K] W) (a b : K) (v w : V) : f (a • v + b • w) = a • f v + b • f w

-/
-- Моё прочтение:
-- Здесь напиши theorem map_linear_combination с собственными параметрами и доказательством.

/- 2. composition_smul

Дано и точная цель (включая все дополнительные условия):
  (f : V →ₗ[K] W) (g : W →ₗ[K] U) (a : K) (v : V) : (g.comp f) (a • v) = a • g (f v)

-/
-- Моё прочтение:
-- Здесь напиши theorem composition_smul с собственными параметрами и доказательством.

/- 3. sum_maps_apply

Дано и точная цель (включая все дополнительные условия):
  (f g : V →ₗ[K] W) (v : V) : (f+g) v = f v + g v

-/
-- Моё прочтение:
-- Здесь напиши theorem sum_maps_apply с собственными параметрами и доказательством.

/- 4. linear_iso

Дано и точная цель (включая все дополнительные условия):
  (f : V →ₗ[K] W) (h : Function.Bijective f) : ∃ e : V ≃ₗ[K] W, ∀ v, e v = f v

-/
-- Моё прочтение:
-- Здесь напиши theorem linear_iso с собственными параметрами и доказательством.

/- Проверка по памяти.
Без подсказок запиши тип композиции и два поля LinearMap. Через два дня повтори map_linear_combination и сравни с №98.map_three.
-/

end DrillLean.LinearAlgebra.Lesson105
