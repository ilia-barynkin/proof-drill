import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.LinearAlgebra.Lesson106

/-!
Урок 106. Произведения и прямые суммы
Источник: Mathematics in Lean, C10 §10.1: binary products/coproducts, indexed products/direct sums.
Перед началом: 105; пары, зависимые функции, конечный носитель.

`V × W` одновременно прямое произведение и прямая сумма двух пространств.
`fst`,`snd` — проекции; `inl`,`inr` — включения v↦(v,0), w↦(0,w).
`f.prod g` собирает две выходные координаты; `f.coprod g` складывает два входа.
Для семейства `V : ι → Type*` произведение `Π i, V i` содержит все семейства,
а `⨁ i, V i` — семейства с конечным носителем. Поэтому для бесконечного ι они различны.
`LinearMap.pi` задаёт отображение в произведение; `DirectSum.toModule` — из суммы.
При конечном ι стандартный `DirectSum.linearEquivFunOnFintype` отождествляет их.
Цель: проверить универсальные свойства на включениях и проекциях.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check LinearMap.prod
#check LinearMap.coprod
#check LinearMap.coprod_inl
#check LinearMap.coprod_inr
#check DirectSum.toModule
#check DirectSum.lof
#check DirectSum.linearEquivFunOnFintype

open scoped DirectSum
variable {K V W U : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]
example (f : U →ₗ[K] V) (g : U →ₗ[K] W) (u : U) : (f.prod g) u = (f u, g u) := rfl
example (f : V →ₗ[K] U) (g : W →ₗ[K] U) (v : V) (w : W) : f.coprod g (v,w) = f v + g w := rfl
example {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    (f : ∀ i, U →ₗ[K] A i) (i : ι) (u : U) : LinearMap.pi f u i = f i u := rfl

/- 1. first_projection

Дано и точная цель (включая все дополнительные условия):
  (f : U →ₗ[K] V) (g : U →ₗ[K] W) : (LinearMap.fst K V W).comp (f.prod g) = f

-/
-- Моё прочтение:
-- Здесь напиши theorem first_projection с собственными параметрами и доказательством.

/- 2. second_inclusion

Дано и точная цель (включая все дополнительные условия):
  (f : V →ₗ[K] U) (g : W →ₗ[K] U) : (f.coprod g).comp (LinearMap.inr K V W) = g

-/
-- Моё прочтение:
-- Здесь напиши theorem second_inclusion с собственными параметрами и доказательством.

/- 3. pair_reconstruct

Дано и точная цель (включая все дополнительные условия):
  (v : V) (w : W) : LinearMap.inl K V W v + LinearMap.inr K V W w = (v,w)

-/
-- Моё прочтение:
-- Здесь напиши theorem pair_reconstruct с собственными параметрами и доказательством.

/- 4. finite_sum_product

Дано и точная цель (включая все дополнительные условия):
  {ι : Type*} [DecidableEq ι] [Fintype ι] (A : ι → Type*) [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)] : Nonempty ((⨁ i, A i) ≃ₗ[K] (Π i, A i))
Применение универсального изоморфизма; объясни, где используется конечность.
-/
-- Моё прочтение:
-- Здесь напиши theorem finite_sum_product с собственными параметрами и доказательством.

/- Проверка по памяти.
Нарисуй типы prod и coprod без справочника. Через четыре дня повтори pair_reconstruct; придумай элемент бесконечного произведения с бесконечным носителем.
-/

end DrillLean.LinearAlgebra.Lesson106
