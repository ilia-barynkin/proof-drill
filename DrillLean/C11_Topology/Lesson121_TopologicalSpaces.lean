import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.C11_Topology.Lesson121

/-!
Урок 121. Открытые множества, окрестности и индуцированные топологии
Источник: Mathematics in Lean, 11.3 Topological spaces.

Предпосылки: №116–118, прообразы и индексированные операции над множествами.

[TopologicalSpace X] задаёт, какие множества X открыты, и законы этой семьи:
univ открыто, произвольное объединение открытых открыто, пересечение двух
открытых открыто. Повторение последнего правила даёт конечные пересечения;
для произвольного бесконечного пересечения такого закона нет.
Метрика порождает топологию, но сама топология не задаёт расстояния.

IsOpen s — утверждение об открытости множества. Запись s ∈ 𝓝 x означает,
что s является окрестностью точки x: есть открытое t с x ∈ t и t ⊆ s.
Поэтому окрестность обязательно содержит x, но не обязана сама быть открыта.
Во втором примере t — свидетель существования, а включение, открытость
и принадлежность x — три отдельных требования к этому t.

Для f : X → Y индуцированная топология TopologicalSpace.induced f TY
на X задаётся прообразами открытых множеств Y. Она — наименее тонкая
топология на X, делающая f непрерывной при фиксированной TY.
Коиндуцированная TopologicalSpace.coinduced f TX на Y, наоборот,
считает множество открытым, если его прообраз открыт в X;
это наиболее тонкая топология на Y, при которой f непрерывна.

Порядок топологий в Lean обратен включению открытых множеств:
TX ≤ TX' означает, что всякое TX'-открытое множество открыто и в TX.
Следовательно, меньшая в этом порядке топология тоньше. Третий пример
сопоставляет два условия непрерывности через induced и coinduced;
сравнивать топологии можно только на одном и том же типе.

TopologicalSpace.mkOfNhds n строит топологию из семейства фильтров n x.
Сам конструктор принимает любое такое семейство. Чтобы доказать, что
окрестности построенной топологии равны именно n x, нужны дополнительные
законы: каждое множество n x содержит x, и принадлежность окрестностям
выполняется локально около x. Они перечислены в nhds_mkOfNhds.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

-- isOpen_univ — готовое доказательство открытости всего пространства.
#check isOpen_univ
-- isOpen_empty — готовое доказательство открытости пустого множества.
#check isOpen_empty
-- isOpen_iUnion принимает ∀ i, IsOpen (U i)
-- и возвращает IsOpen (⋃ i, U i); конечность индексов не требуется.
#check isOpen_iUnion
-- pure_le_nhds утверждает pure x ≤ 𝓝 x для каждой x.
-- С учётом порядка фильтров это означает: каждая окрестность x содержит x.
#check pure_le_nhds
-- Эта эквивалентность выражает локальность окрестностей:
-- свойство верно около x тогда и только тогда, когда около x оно
-- верно в некоторой окрестности каждой достаточно близкой точки y.
#check eventually_eventually_nhds
-- mkOfNhds — определение топологии из функции n : X → Filter X;
-- результат имеет тип TopologicalSpace X, а не тип доказательства равенства фильтров.
#check TopologicalSpace.mkOfNhds
-- nhds_mkOfNhds уже является теоремой: при pure ≤ n и указанном
-- условии локальности она доказывает 𝓝 a = n a в построенной топологии.
#check TopologicalSpace.nhds_mkOfNhds
-- induced_compose связывает две последовательные индуцированные
-- топологии с одной топологией, индуцированной композицией функций.
#check induced_compose

-- Слева Continuous f, справа сохранение открытости при взятии прообраза.
-- continuous_def даёт именно эту эквивалентность; топологии X и Y
-- уже переданы экземплярами, поэтому явных дополнительных аргументов нет.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    Continuous f ↔ ∀ s, IsOpen s → IsOpen (f ⁻¹' s) := continuous_def

-- Для фиксированных x и s лемма mem_nhds_iff раскрывает, какие данные
-- подтверждают принадлежность s фильтру 𝓝 x: множество t, t ⊆ s,
-- IsOpen t и x ∈ t. Полная правая часть, а не одно из условий, равносильна цели слева.
example {X : Type*} [TopologicalSpace X] {x : X} {s : Set X} :
    s ∈ 𝓝 x ↔ ∃ t, t ⊆ s ∧ IsOpen t ∧ x ∈ t := mem_nhds_iff

-- TX и TY здесь передаются явно, а не выбираются как экземпляры.
-- Слева сравниваются топологии на Y, справа — на X.
-- coinduced_le_iff_le_induced утверждает равносильность этих условий
-- при фиксированной f; направление порядка нельзя заменить включением открытых.
example {X Y : Type*} (f : X → Y) (TX : TopologicalSpace X) (TY : TopologicalSpace Y) :
    TopologicalSpace.coinduced f TX ≤ TY ↔ TX ≤ TopologicalSpace.induced f TY :=
  coinduced_le_iff_le_induced

/- 1. finite_open_intersection
Дано:
  {X ι : Type*} [TopologicalSpace X] [Fintype ι] (s : ι → Set X) (hs : ∀ i, IsOpen (s i))
Докажи:
  IsOpen (⋂ i, s i)

-/
-- Моё прочтение:
-- Здесь напиши theorem finite_open_intersection и доказательство.

/- 2. nhds_locality
Дано:
  {α : Type*} (n : α → Filter α) (H₀ : ∀ a, pure a ≤ n a) (H : ∀ a : α, ∀ p : α → Prop, (∀ᶠ x in n a, p x) → ∀ᶠ y in n a, ∀ᶠ x in n y, p x)
Докажи:
  ∀ a, ∀ s ∈ n a, ∃ t ∈ n a, t ⊆ s ∧ ∀ a' ∈ t, s ∈ n a'

-/
-- Моё прочтение:
-- Здесь напиши theorem nhds_locality и доказательство.

/- 3. coinduced_composition
Дано:
  {X Y Z : Type*} (f : X → Y) (g : Y → Z) (TX : TopologicalSpace X) (TZ : TopologicalSpace Z)
Докажи:
  @Continuous Y Z (TopologicalSpace.coinduced f TX) TZ g ↔ @Continuous X Z TX TZ (g ∘ f)

-/
-- Моё прочтение:
-- Здесь напиши theorem coinduced_composition и доказательство.

/- 4. product_topology
Дано:
  (ι : Type*) (X : ι → Type*) (T : ∀ i, TopologicalSpace (X i))
Докажи:
  (Pi.topologicalSpace : TopologicalSpace (∀ i, X i)) = ⨅ i, TopologicalSpace.induced (fun x => x i) (T i)
Короткое доказательство допустимо; словами объясни, почему используется inf,
а не sup, с учётом обратного порядка топологий.
-/
-- Моё прочтение:
-- Здесь напиши theorem product_topology и доказательство.

/- По памяти: Выпиши отличие открытого множества от окрестности. Какая топология тоньше при T ≤ T'? -/

end DrillLean.C11_Topology.Lesson121
