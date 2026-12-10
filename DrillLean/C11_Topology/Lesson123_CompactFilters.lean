import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.C11_Topology.Lesson123

/-!
Урок 123. Компактность через фильтры и непрерывный образ
Источник: Mathematics in Lean, 11.3 Topological spaces.

Предпосылки: №116–117,121, inf фильтров и образы множеств.

ClusterPt x F — утверждение о кластерной точке фильтра F.
По определению оно означает NeBot (𝓝 x ⊓ F). Невырожденность этого
пересечения фильтров выражает совместимость двух требований:
любая окрестность x встречает любое большое множество F.
Если F невырожден и сходится к x, то x является кластерной точкой;
обратное в общем случае неверно. Без NeBot F даже прямое утверждение
о сходимости не исключает вырожденный фильтр ⊥.

IsCompact s — свойство множества: каждый невырожденный фильтр F,
сосредоточенный на s, имеет кластерную точку a в самом s.
Сосредоточенность записывается F ≤ 𝓟 s и означает s ∈ F.
В результате ∃ a ∈ s, ClusterPt a F отдельно указываются точка a,
её принадлежность s и доказательство кластерности.

Это определение работает без метрики и без хаусдорфовости.
Для вывода замкнутости компактного множества уже нужны дополнительные
условия разделимости, например T2Space. Поэтому нельзя автоматически
заменять IsCompact s на IsClosed s или наоборот.

Непрерывные отображения сохраняют компактность образа. Операции map,
comap и главный фильтр позволяют описывать фильтры на образе и источнике,
не выбирая последовательности. Равенство push_pull ниже согласует эти
операции; само равенство ещё не утверждает невырожденность обеих сторон.

Другой язык компактности — конечное подпокрытие из каждого открытого
покрытия. Теорема elim_finite_subcover принимает именно открытое покрытие
и возвращает конечный набор индексов. Можно использовать предыдущие
самостоятельные задания этого урока.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

-- push_pull даёт map f (F ⊓ comap f G) = map f F ⊓ G.
-- Внутри map фильтры живут на источнике f, снаружи — на цели.
#check Filter.push_pull
-- map_principal вычисляет map f (𝓟 s) как 𝓟 (f '' s):
-- главный фильтр множества переносится в главный фильтр его образа.
#check Filter.map_principal
-- NeBot.of_map получает невырожденность map f F и заключает NeBot F.
-- Направление важно: здесь используется доказательство о фильтре образов.
#check Filter.NeBot.of_map
-- ClusterPt.map переносит кластерную точку при двух условиях:
-- непрерывности f в этой точке и Tendsto f F G между рассматриваемыми фильтрами.
#check ClusterPt.map
-- elim_finite_subcover получает IsCompact s, семейство U, открытость
-- каждого U i и s ⊆ ⋃ i, U i. Результат предъявляет конечный набор индексов
-- с тем же свойством покрытия s.
#check IsCompact.elim_finite_subcover
-- IsCompact.image принимает компактность s и Continuous f
-- и возвращает IsCompact (f '' s); это теорема, а не определение образа.
#check IsCompact.image

-- ClusterPt определено через NeBot пересечения 𝓝 x ⊓ F.
-- После раскрытия определения обе части эквивалентности совпадают,
-- поэтому доказательство Iff.rfl не требует дополнительных гипотез.
example {X : Type*} [TopologicalSpace X] {F : Filter X} {x : X} :
    ClusterPt x F ↔ NeBot (𝓝 x ⊓ F) := Iff.rfl

-- В правой части F произволен, но ограничен [NeBot F] и F ≤ 𝓟 s.
-- Точка a выбирается после F и может зависеть от него. Это точное
-- раскрытие определения IsCompact, поэтому подходит Iff.rfl.
example {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsCompact s ↔ ∀ (F : Filter X) [NeBot F],
      F ≤ 𝓟 s → ∃ a ∈ s, ClusterPt a F := Iff.rfl

-- hx : ClusterPt x F относится к источнику. hc утверждает непрерывность
-- f в точке x, а hf связывает поведение f на всём фильтре F с G.
-- Метод hx.map получает оба доказательства и возвращает ClusterPt (f x) G,
-- что совпадает с целью. Одно условие hc не заменяет связь фильтров hf.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {F : Filter X} {G : Filter Y} (hx : ClusterPt x F)
    {f : X → Y} (hc : ContinuousAt f x) (hf : Tendsto f F G) :
    ClusterPt (f x) G := hx.map hc hf

/- 1. compact_cluster
Дано:
  {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s) (F : Filter X) [NeBot F] (hF : F ≤ 𝓟 s)
Докажи:
  ∃ a ∈ s, ClusterPt a F

-/
-- Моё прочтение:
-- Здесь напиши theorem compact_cluster и доказательство.

/- 2. image_push_pull
Дано:
  {X Y : Type*} (f : X → Y) (s : Set X) (F : Filter Y)
Докажи:
  map f (𝓟 s ⊓ comap f F) = 𝓟 (f '' s) ⊓ F

-/
-- Моё прочтение:
-- Здесь напиши theorem image_push_pull и доказательство.

/- 3. compact_image_reconstruction
Дано:
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {s : Set X} (hs : IsCompact s)
Докажи:
  IsCompact (f '' s)
В этом задании раскрой IsCompact и построй поднятый фильтр;
готовая IsCompact.image оставлена для последующего повторения.
-/
-- Моё прочтение:
-- Здесь напиши theorem compact_image_reconstruction и доказательство.

/- 4. finite_subcover
Дано:
  {X ι : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s) (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : s ⊆ ⋃ i, U i)
Докажи:
  ∃ t : Finset ι, s ⊆ ⋃ i ∈ t, U i

-/
-- Моё прочтение:
-- Здесь напиши theorem finite_subcover и доказательство.

/- По памяти: Отличи Tendsto от ClusterPt. Где в доказательстве образа нужна невырожденность? -/

end DrillLean.C11_Topology.Lesson123
