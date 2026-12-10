# Читшит: функции

[Маршрут и пояснения](README.md). Контекст: `import Mathlib`, `open Set Function`; версия определяется проектом.

`α`, `β`, `γ`, `I` — типы. Если раздел не уточняет иначе, `f : α → β`, `g : β → γ`, `s t : Set α`, `u v : Set β`, `w : Set γ`. Образ $f[s]$ записывается `f '' s : Set β`, прообраз $f^{-1}[u]$ — `f ⁻¹' u : Set α`.

Вызовы предполагают объявленные рядом данные. Записи `Injective f`, `Surjective f` и подобные — утверждения; применять можно их доказательства, например `hf : Injective f`. Неявные параметры теорем Lean восстанавливает из аргументов или ожидаемой цели.

## Функции и их свойства

В первых двух строках `p q : α → β`, `x : α`. В строке с `congrArg` дана функция `k : α → β` и аргументы `a b : α`. Для композиции используются `f` и `g` из общего контекста.

| Утверждение / действие | Данные | Имя и вызов |
|---|---|---|
| Из равенства значений получить `p = q` | `h : ∀ x, p x = q x` | Теорема `funext h`; тактика `funext x` оставляет цель `p x = q x` |
| Из `p = q` получить `p x = q x` | `h : p = q`, `x : α` | `congrFun h x` |
| Из `a = b` получить `k a = k b` | `h : a = b` | `congrArg k h` |
| $(g\circ f)(x)=g(f(x))$ | `x : α`; дополнительных доказательств нет | `Function.comp_apply` |
| Равные значения дают равные аргументы | `hf : Injective f`, `hxy : f x = f y` | `hf hxy : x = y`; определение — `Function.Injective` |
| У значения есть прообраз | `hf : Surjective f`, `y : β` | `hf y : ∃ x, f x = y`; определение — `Function.Surjective` |
| Инъективность и сюръективность одновременно | `hf : Bijective f` | `hf.1 : Injective f`, `hf.2 : Surjective f`; `Function.Bijective` |
| Инъективность $g\circ f$ | `hg : Injective g`, `hf : Injective f` | `hg.comp hf`; `Function.Injective.comp` |
| Сюръективность $g\circ f$ | `hg : Surjective g`, `hf : Surjective f` | `hg.comp hf`; `Function.Surjective.comp` |
| Инъективность внутренней функции | `h : Injective (g ∘ f)` | `h.of_comp : Injective f`; `Function.Injective.of_comp` |
| Сюръективность внешней функции | `h : Surjective (g ∘ f)` | `h.of_comp : Surjective g`; `Function.Surjective.of_comp` |

## Принадлежность и включения

Здесь `x : α`, `y : β`. Для эквивалентности `e : P ↔ Q` направление `e.mp` принимает доказательство `P` и возвращает `Q`, а `e.mpr` действует обратно. Принадлежность прообразу совпадает с условием на значение по определению; принадлежность образу содержит существование аргумента.

| Математика | Данные для применения | Имя / вызов |
|---|---|---|
| $x\in f^{-1}[u]\Longleftrightarrow f(x)\in u$ | `x`, `f`, `u` определяются контекстом | `Set.mem_preimage` |
| $y\in f[s]\Longleftrightarrow\exists x\in s,\ f(x)=y$ | Явно задаются функция, множество и значение | `Set.mem_image f s y` |
| $x\in s\Rightarrow f(x)\in f[s]$ | `hx : x ∈ s` | `Set.mem_image_of_mem f hx` |
| $s\subseteq t\Rightarrow f[s]\subseteq f[t]$ | `h : s ⊆ t` | `Set.image_mono h` |
| $f[s]\subseteq u\Longleftrightarrow s\subseteq f^{-1}[u]$ | `.mpr` принимает `h : s ⊆ f ⁻¹' u`; `.mp` — доказательство `h : f '' s ⊆ u` | `Set.image_subset_iff` |
| $s\subseteq f^{-1}[f[s]]$ | Дополнительных условий на функцию нет | `Set.subset_preimage_image f s` |
| $f[f^{-1}[u]]\subseteq u$ | Дополнительных условий на функцию нет | `Set.image_preimage_subset f u` |

## Равенства и условия библиотечных лемм

Здесь перечислены **достаточные условия библиотечных лемм**. «Нет» означает отсутствие дополнительных доказательств; функции и множества имеют типы из общего контекста. Условие теоремы не обязано быть необходимым для равенства на одном конкретном множестве.

| Формула | Условия | Вызов / имя |
|---|---|---|
| $f^{-1}[f[s]]=s$ | `hf : Injective f` | `Set.preimage_image_eq s hf` |
| $f[f^{-1}[u]]=u$ | `hf : Surjective f` | `Set.image_preimage_eq u hf` |
| $f[s\cup t]=f[s]\cup f[t]$ | нет | `Set.image_union f s t` |
| $f[s\cap t]\subseteq f[s]\cap f[t]$ | нет | `Set.image_inter_subset f s t` |
| $f[s\cap t]=f[s]\cap f[t]$ | `hf : Injective f` | `Set.image_inter hf` |
| $f[s\setminus t]=f[s]\setminus f[t]$ | `hf : Injective f` | `Set.image_sdiff hf s t` |
| $f[s\cap f^{-1}[u]]=f[s]\cap u$ | нет | `Set.image_inter_preimage f s u` |
| $(g\circ f)[s]=g[f[s]]$ | нет | `Set.image_comp g f s` |
| $(g\circ f)^{-1}[w]=f^{-1}[g^{-1}[w]]$ | $w\subseteq\gamma$ | `Set.preimage_comp` |
| $f^{-1}[u\cap v]=f^{-1}[u]\cap f^{-1}[v]$ | нет | `Set.preimage_inter` |
| $f^{-1}[u\cup v]=f^{-1}[u]\cup f^{-1}[v]$ | нет | `Set.preimage_union` |
| $f^{-1}[u\setminus v]=f^{-1}[u]\setminus f^{-1}[v]$ | нет | `Set.preimage_sdiff f u v` |
| $f^{-1}[u^c]=(f^{-1}[u])^c$ | нет | `Set.preimage_compl` |

## Семейства

Пусть `A : I → Set α` и `B : I → Set β` — семейства множеств. Индекс `i : I` выбирает одно множество `A i` или `B i`. Тип `I` может быть пустым; утверждение его непустоты — отдельное условие.

| Формула | Условия | Имя |
|---|---|---|
| $f^{-1}[\bigcup_i B_i]=\bigcup_i f^{-1}[B_i]$ | нет | `Set.preimage_iUnion` |
| $f^{-1}[\bigcap_i B_i]=\bigcap_i f^{-1}[B_i]$ | нет | `Set.preimage_iInter` |
| $f[\bigcup_i A_i]=\bigcup_i f[A_i]$ | нет | `Set.image_iUnion` |
| $f[\bigcap_i A_i]\subseteq\bigcap_i f[A_i]$ | нет | `Set.image_iInter_subset A f` |
| $f[\bigcap_i A_i]=\bigcap_i f[A_i]$ | `hf : Bijective f`, любой I | `Set.image_iInter hf A` |
| То же равенство | `Injective f` и непустой I | результат №68.4; это не сигнатура `Set.image_iInter` |

## Множество значений и ограничение

`range f : Set β` содержит все значения функции. У него нет ограничения на аргумент множеством `s`. Для `InjOn` и `MapsTo`, напротив, принадлежность `s` — часть необходимых данных. В этих двух строках `x y : α` обозначают аргументы; в строке о `range` элемент `y : β` обозначает значение.

| Формула | Имя и использование |
|---|---|
| $y\in\operatorname{range}(f)\Longleftrightarrow\exists x,\ f(x)=y$ | `Set.mem_range` |
| $\operatorname{range}(f)=\beta\Longleftrightarrow\operatorname{Surjective}(f)$ | `Set.range_eq_univ`; полное множество в Lean — `univ` |
| $\operatorname{range}(g\circ f)=g[\operatorname{range}(f)]$ | `Set.range_comp g f` |
| $\forall x,y\in s,\ f(x)=f(y)\Rightarrow x=y$ | При `hf : Set.InjOn f s`, `hx : x ∈ s`, `hy : y ∈ s`, `hxy : f x = f y` применение `hf hx hy hxy` даёт `x = y` |
| $\forall x\in s,\ f(x)\in u$ | При `hf : Set.MapsTo f s u`, `hx : x ∈ s` применение `hf hx` даёт `f x ∈ u` |

## Обратные и выбор

В этом блоке `f : α → β`, **`g : β → α`**. Пусть `hl : LeftInverse g f` и `hr : RightInverse g f` — доказательства соответствующих свойств. Для выбора отдельно заданы `P : α → Prop` и `h : ∃ x, P x`.

| Формула / действие | Точное имя и использование |
|---|---|
| $\forall x,\ g(f(x))=x$ | Определение `Function.LeftInverse g f`; `hl x : g (f x) = x` |
| $\forall y,\ f(g(y))=y$ | Определение `Function.RightInverse g f`; `hr y : f (g y) = y` |
| Из левой обратной получить инъективность f | `hl.injective : Injective f`; `Function.LeftInverse.injective` |
| Из правой обратной получить сюръективность f | `hr.surjective : Surjective f`; `Function.RightInverse.surjective` |
| $g\circ f=\operatorname{id}_{\alpha}$ | `hl.comp_eq_id`; `Function.LeftInverse.comp_eq_id` |
| Выбрать элемент из существования | `Classical.choose h : α` |
| Подтвердить свойство выбранного элемента | `Classical.choose_spec h : P (Classical.choose h)` |

`Classical.choose h` — элемент, а `Classical.choose_spec h` — доказательство. Для определения, использующего такой выбор без алгоритма вычисления, требуется `noncomputable`. Если конструкция должна вернуть элемент даже при отсутствии подходящего свидетеля, условие `[Inhabited α]` предоставляет запасной `default : α`; оно не доказывает существование элемента с заданным свойством.

## Разбор принадлежности образу и множеству значений

Это два независимых фрагмента внутри доказательства. В обоих объявлены `f : α → β` и `y : β`; в первом также дано `s : Set α`. Угловые скобки в `rcases` — шаблон извлечения из уже данного доказательства.

```lean
-- Дано hy : y ∈ f '' s.
rcases hy with ⟨x, hx, hxy⟩
-- Получены x : α, hx : x ∈ s, hxy : f x = y.
```

Ожидаемая форма принадлежности образу — `∃ x, x ∈ s ∧ f x = y`. Внешний шаблон извлекает свидетель `x`, внутренний — два доказательства `hx` и `hxy`. Для множества всех значений требуется только существование аргумента с нужным значением:

```lean
-- Дано hy : y ∈ Set.range f.
rcases hy with ⟨x, hxy⟩
-- Получены x : α и hxy : f x = y.
```

Свидетель в обоих случаях — `x`. Отдельной принадлежности `x ∈ s` во втором фрагменте нет, поскольку `range` допускает любой аргумент типа `α`.

Для запоминания в первую очередь: `image_subset_iff`, `preimage_image_eq`, `image_preimage_eq`, `image_inter`, `preimage_comp`, `image_comp`. Каждый раз воспроизводи условия, а не только имя.
