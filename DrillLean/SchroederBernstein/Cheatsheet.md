# Кантор–Бернштейн: точные направления лемм

Контекст: Lean/mathlib `v4.34.0`, `import Mathlib`, `open Set Function`. Для `invFun` нужны `noncomputable section` и `[Nonempty β]`; для проверки принадлежности произвольному множеству — `classical` или `open Classical`.

| Утверждение | Точное имя | Гипотезы и вызов |
|---|---|---|
| Левая обратная делает функцию инъективной | `Function.LeftInverse.injective` | `h : LeftInverse g f`, то есть `∀ x, g (f x) = x`; `h.injective` |
| Правая обратная делает функцию сюръективной | `Function.RightInverse.surjective` | `h : RightInverse g f`, то есть `∀ y, f (g y) = y`; `h.surjective` |
| Выбранный прообраз образа возвращает исходный аргумент | `Function.leftInverse_invFun` | `g : β → α`, `[Nonempty β]`, `hg : Injective g`; `leftInverse_invFun hg y : invFun g (g y) = y` |
| Образ выбранного прообраза возвращает точку образа | `Function.invFun_eq` | `hx : ∃ y, g y = x`; `invFun_eq hx : g (invFun g x) = x` |
| Принадлежность образу | `Set.mem_image` | `x ∈ g '' s ↔ ∃ y ∈ s, g y = x`; `rcases hx with ⟨y, hy, hxy⟩` |
| Принадлежность объединению | `Set.mem_iUnion` | `x ∈ ⋃ n, A n ↔ ∃ n, x ∈ A n`; `mem_iUnion.mpr ⟨n, hn⟩` |
| Инъективность сокращает одинаковую функцию | `Function.Injective` | `hg : Injective g`, `h : g a = g b`; `hg h : a = b` |
| Биективность — две части | `Function.Bijective` | `⟨hinjective, hsurjective⟩` |
| Кантор–Бернштейн как готовая теорема | `Function.Embedding.schroeder_bernstein` | `hf : Injective f`, `hg : Injective g`; `Function.Embedding.schroeder_bernstein hf hg : ∃ h, Bijective h`; **без** `Nonempty` |
| Разбор пустоты типа | `isEmpty_or_nonempty` | `cases isEmpty_or_nonempty β with ...`; после выбора ветки `letI := h` устанавливает экземпляр |

`layer`, `region`, `candidate` — локальные имена курса, не библиотечные леммы. Их определения повторены в №139–140 для независимой компиляции.

Математические опоры: $g(f(A))\subseteq A$ и $x\notin A\Rightarrow x\in g(\beta)$. Для инъективности `candidate` нужна инъективность $f$; для сюръективности нужна инъективность $g$. Для итоговой биекции нужны обе.

В №138 разрешено применять готовый Кантор–Бернштейн. В №140 такая строка докажет существование математически, но не выполнит задачу реконструкции конкретной функции `candidate`.
