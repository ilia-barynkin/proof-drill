import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.C11_Topology.Lesson122

/-!
Урок 122. Разделимость и продолжение с плотного подмножества
Источник: Mathematics in Lean, 11.3 Topological spaces.

Предпосылки: №117,121, подтипы множеств, непрерывность на подпространстве
и выбор функции из утверждения ∀ x, ∃ y.

Если A : Set X используется как тип, его элемент a : A содержит точку
X и доказательство её принадлежности A. Функция ((↑) : A → X), то есть
Subtype.val, забывает доказательство и возвращает точку X.
Топология на A индуцирована этим включением. Поэтому окрестности a
в A и окрестности (a : X) в X — фильтры на разных типах.

Фильтр comap ((↑) : A → X) (𝓝 x) живёт на A и описывает приближение
к x : X через точки A. Точка x не обязана лежать в A.
Если A плотно, каждая окрестность x встречает A, поэтому этот фильтр
невырожден. В отличие от этого, пустой прообраз некоторой окрестности
сделал бы фильтр вырожденным. Во втором примере плотность переводится
в NeBot точной эквивалентностью о замыкании.

[T2Space Y] выражает хаусдорфовость и гарантирует единственность предела
по невырожденному фильтру. Условие NeBot существенно: по фильтру ⊥
любая функция формально стремится к любой точке.
[RegularSpace Y] позволяет выбрать базис замкнутых окрестностей.
[T3Space Y] объединяет регулярность с условием T0 и тем самым даёт
нужную здесь хаусдорфовость; эти классы — математические предположения,
а не тактики получения предела.

В вопросе о продолжении f : A → Y рассматривается кандидат φ : X → Y
и условие: около каждого x значения f на A стремятся к φ x.
Существование таких пределов — отдельная гипотеза, которая не следует
из одной непрерывности f на A. Последний готовый пример только меняет
форму фильтра в этом условии для уже имеющейся точки a : A;
он сам по себе не доказывает непрерывность φ на всём X.
Можно использовать свои предыдущие задания этого урока.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

-- nhds_basis_opens' задаёт базис 𝓝 x открытыми окрестностями:
-- индекс — множество s, условие допуска — s ∈ 𝓝 x ∧ IsOpen s.
#check nhds_basis_opens'
-- closed_nhds_basis заменяет открытые окрестности замкнутыми
-- при RegularSpace; принадлежность s ∈ 𝓝 x по-прежнему требуется.
#check closed_nhds_basis
-- tendsto_left_iff использует базис источника: для каждого большого
-- множества цели нужно найти допустимый базисный элемент источника,
-- который отображается в это множество.
#check Filter.HasBasis.tendsto_left_iff
-- tendsto_right_iff использует базис цели: достаточно eventually
-- попадать в каждый его допустимый элемент. Это другой порядок использования базиса.
#check Filter.HasBasis.tendsto_right_iff
-- Эта эквивалентность связывает x ∈ closure A с невырожденностью
-- фильтра приближения к x через подтип A.
#check mem_closure_iff_comap_neBot
-- tendsto_nhds_unique принимает два предела одной функции по одному
-- невырожденному фильтру в T2-пространстве и возвращает равенство пределов.
#check tendsto_nhds_unique

-- В HasBasis индексом служит множество s. Условие s ∈ 𝓝 a ∧ IsClosed s
-- допускает только замкнутые окрестности; функция id возвращает само s
-- как базисное множество. closed_nhds_basis a имеет точно такой тип.
example {X : Type*} [TopologicalSpace X] [RegularSpace X] (a : X) :
    (𝓝 a).HasBasis (fun s : Set X => s ∈ 𝓝 a ∧ IsClosed s) id :=
  closed_nhds_basis a

-- hA : Dense A после применения к x даёт hA x : x ∈ closure A.
-- simpa переписывает этот тип по mem_closure_iff_comap_neBot
-- и получает требуемый NeBot фильтра на A. Новый свидетель x не выбирается.
example {X : Type*} [TopologicalSpace X] {A : Set X} (hA : Dense A) (x : X) :
    (comap ((↑) : A → X) (𝓝 x)).NeBot := by
  simpa [mem_closure_iff_comap_neBot] using hA x

-- hφ ожидает точку X; в hφ a элемент подтипа автоматически приводится к X.
-- Результат использует comap включения (𝓝 (a : X)) как фильтр источника.
-- nhds_induced отождествляет этот фильтр с 𝓝 a в подпространстве A.
-- simpa выполняет это переписывание и получает нужный Tendsto
-- с тем же значением φ a; дополнительное предположение о плотности здесь не нужно.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {f : A → Y} {φ : X → Y}
    (hφ : ∀ x, Tendsto f (comap (↑) (𝓝 x)) (𝓝 (φ x))) (a : A) :
    Tendsto f (𝓝 a) (𝓝 (φ a)) := by
  simpa [nhds_induced] using hφ a

/- 1. unique_limit
Дано:
  {X : Type*} [TopologicalSpace X] [T2Space X] {u : ℕ → X} {a b : X} (ha : Tendsto u atTop (𝓝 a)) (hb : Tendsto u atTop (𝓝 b))
Докажи:
  a = b

-/
-- Моё прочтение:
-- Здесь напиши theorem unique_limit и доказательство.

/- 2. open_lift
Дано:
  {X Y A : Type*} [TopologicalSpace X] {c : A → X} {f : A → Y} {x : X} {F : Filter Y} (h : Tendsto f (comap c (𝓝 x)) F) {V' : Set Y} (V'_in : V' ∈ F)
Докажи:
  ∃ V ∈ 𝓝 x, IsOpen V ∧ c ⁻¹' V ⊆ f ⁻¹' V'

-/
-- Моё прочтение:
-- Здесь напиши theorem open_lift и доказательство.

/- 3. extension_continuous
Дано:
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T3Space Y] {A : Set X} (hA : ∀ x, x ∈ closure A) {f : A → Y} (φ : X → Y) (hφ : ∀ x, Tendsto f (comap (↑) (𝓝 x)) (𝓝 (φ x)))
Докажи:
  Continuous φ

-/
-- Моё прочтение:
-- Здесь напиши theorem extension_continuous и доказательство.

/- 4. dense_extension
Дано:
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T3Space Y] {A : Set X} (hA : ∀ x, x ∈ closure A) {f : A → Y} (f_cont : Continuous f) (hf : ∀ x : X, ∃ c : Y, Tendsto f (comap (↑) (𝓝 x)) (𝓝 c))
Докажи:
  ∃ φ : X → Y, Continuous φ ∧ ∀ a : A, φ a = f a

-/
-- Моё прочтение:
-- Здесь напиши theorem dense_extension и доказательство.

/- По памяти: Почему comap окрестностей невырожден? В каком месте используется непрерывность исходной f? -/

end DrillLean.C11_Topology.Lesson122
