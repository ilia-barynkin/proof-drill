import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.LinearAlgebra.Lesson109

/-!
Урок 109. Многочлен от оператора и собственные векторы
Источник: Mathematics in Lean, C10 §10.3: endomorphism algebra, coprime kernel decomposition, eigenspaces, minpoly, Cayley–Hamilton.
Перед началом: 104,105,107–108; тождество Безу; конечномерность как гипотеза (подробнее 112).

`Module.End K V` — линейные отображения V→V; произведение φ*ψ — композиция φ после ψ.
Они образуют K-алгебру: многочлен P можно подставить в оператор как `aeval φ P`.
Операторы в целом не коммутируют, но многочлены от одного φ коммутируют.
Для многочленов `IsCoprime P Q` означает ∃ A B, A*P+B*Q=1 — тождество Безу.
`φ.eigenspace a` — ker(φ−a•1); `φ.HasEigenvector a v` дополнительно требует v≠0.
`HasEigenvalue a` означает ненулевое собственное подпространство; `φ.Eigenvalues`
— подтип скаляров с этим свойством. `minpoly K φ` — минимальный многочлен.
`[FiniteDimensional K V]` означает конечномерность (над полем — существование
конечного базиса). При этом собственные значения совпадают с корнями minpoly. `φ.charpoly`
— характеристический многочлен; теорема Кэли–Гамильтона даёт aeval φ φ.charpoly=0.
Цель: получить разложение ядер из Безу, затем связать его с собственными подпространствами.
Общие теоремы о minpoly и charpoly здесь применяются, их доказательства не реконструируются.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check Module.End.mul_eq_comp
#check Polynomial.aeval_X
#check Module.End.eigenspace_def
#check Module.End.hasEigenvalue_iff_isRoot
#check LinearMap.aeval_self_charpoly

open Polynomial Module LinearMap
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
example (φ ψ : End K V) : φ*ψ = φ.comp ψ := rfl
example (φ : End K V) : aeval φ (X : K[X]) = φ := aeval_X φ
example (φ : End K V) (a : K) : φ.eigenspace a = LinearMap.ker (φ-a•1) := End.eigenspace_def
example [FiniteDimensional K V] (φ : End K V) : aeval φ φ.charpoly = 0 := φ.aeval_self_charpoly

/- 1. coprime_kernel_intersection

Дано и точная цель (включая все дополнительные условия):
  (P Q : K[X]) (h : IsCoprime P Q) (φ : End K V) : ker (aeval φ P) ⊓ ker (aeval φ Q) = ⊥

-/
-- Моё прочтение:
-- Здесь напиши theorem coprime_kernel_intersection с собственными параметрами и доказательством.

/- 2. coprime_kernel_sum

Дано и точная цель (включая все дополнительные условия):
  (P Q : K[X]) (h : IsCoprime P Q) (φ : End K V) : ker (aeval φ P) ⊔ ker (aeval φ Q) = ker (aeval φ (P*Q))
Синтез. Разбей на два включения; общие промежуточные утверждения можно оформлять отдельными леммами.
-/
-- Моё прочтение:
-- Здесь напиши theorem coprime_kernel_sum с собственными параметрами и доказательством.

/- 3. eigenvector_equation

Дано и точная цель (включая все дополнительные условия):
  (φ : End K V) (a : K) (v : V) (h : v ∈ φ.eigenspace a) : φ v = a • v

-/
-- Моё прочтение:
-- Здесь напиши theorem eigenvector_equation с собственными параметрами и доказательством.

/- 4. eigenvalue_root

Дано и точная цель (включая все дополнительные условия):
  [FiniteDimensional K V] (φ : End K V) (a : K) : φ.HasEigenvalue a ↔ (minpoly K φ).IsRoot a

-/
-- Моё прочтение:
-- Здесь напиши theorem eigenvalue_root с собственными параметрами и доказательством.

/- Проверка по памяти.
Почему в Безу можно переставлять P и Q, но нельзя произвольно переставлять операторы? Через неделю повтори coprime_kernel_intersection, затем вернись к coprime_kernel_sum.
-/

end DrillLean.LinearAlgebra.Lesson109
