# Читшит: функции

[Маршрут и пояснения](README.md) · Lean / mathlib 4.34.0.

Пусть $f:\alpha\to\beta$, $g:\beta\to\gamma$, $s,t\subseteq\alpha$, $u,v\subseteq\beta$. Образ $f[s]$ в Lean — `f '' s`; прообраз $f^{-1}[u]$ — `f ⁻¹' u`.

## Функции и их свойства

| Утверждение / действие | Lean |
|---|---|
| $(\forall x,\ f(x)=g(x))\Rightarrow f=g$ | `funext h`; в тактиках `funext x` |
| Из $f=g$ получить $f(x)=g(x)$ | `congrFun h x` |
| Из $a=b$ получить $k(a)=k(b)$ | `congrArg k h` |
| $(g\circ f)(x)=g(f(x))$ | `Function.comp_apply` |
| $\forall x_1,x_2,\ f(x_1)=f(x_2)\Rightarrow x_1=x_2$ | `Function.Injective f`; применить `hf hxy` |
| $\forall y,\exists x,\ f(x)=y$ | `Function.Surjective f`; разобрать `hf y` |
| Инъективность и сюръективность одновременно | `Function.Bijective f`; компоненты `.1`, `.2` |
| Инъективность $g\circ f$ из инъективности обоих | `hg.comp hf` (`Function.Injective.comp`) |
| Сюръективность $g\circ f$ из сюръективности обоих | `hg.comp hf` (`Function.Surjective.comp`) |
| Из инъективности $g\circ f$ получить инъективность $f$ | `h.of_comp` (`Function.Injective.of_comp`) |
| Из сюръективности $g\circ f$ получить сюръективность $g$ | `h.of_comp` (`Function.Surjective.of_comp`) |

В первой строке $f,g$ имеют одинаковые область определения и область значений.

## Принадлежность и включения

| Математика | Имя / вызов |
|---|---|
| $x\in f^{-1}[u]\Longleftrightarrow f(x)\in u$ | `Set.mem_preimage` |
| $y\in f[s]\Longleftrightarrow\exists x\in s,\ f(x)=y$ | `Set.mem_image f s y` |
| $x\in s\Rightarrow f(x)\in f[s]$ | `Set.mem_image_of_mem f hx` |
| $s\subseteq t\Rightarrow f[s]\subseteq f[t]$ | `Set.image_mono h` |
| $f[s]\subseteq u\Longleftrightarrow s\subseteq f^{-1}[u]$ | `Set.image_subset_iff` |
| $s\subseteq f^{-1}[f[s]]$ | `Set.subset_preimage_image f s` |
| $f[f^{-1}[u]]\subseteq u$ | `Set.image_preimage_subset f u` |

## Равенства и необходимые для вызова леммы условия

Здесь перечислены **достаточные условия библиотечных лемм**. Это не утверждение, что каждое условие необходимо для каждого конкретного множества.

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
| $f^{-1}[u\setminus v]=f^{-1}[u]\setminus f^{-1}[v]$ | нет | `Set.preimage_sdiff` |
| $f^{-1}[u^c]=(f^{-1}[u])^c$ | нет | `Set.preimage_compl` |

## Семейства

Пусть $A:I\to\operatorname{Set}(\alpha)$, $B:I\to\operatorname{Set}(\beta)$.

| Формула | Условия | Имя |
|---|---|---|
| $f^{-1}[\bigcup_i B_i]=\bigcup_i f^{-1}[B_i]$ | нет | `Set.preimage_iUnion` |
| $f^{-1}[\bigcap_i B_i]=\bigcap_i f^{-1}[B_i]$ | нет | `Set.preimage_iInter` |
| $f[\bigcup_i A_i]=\bigcup_i f[A_i]$ | нет | `Set.image_iUnion` |
| $f[\bigcap_i A_i]\subseteq\bigcap_i f[A_i]$ | нет | `Set.image_iInter_subset A f` |
| $f[\bigcap_i A_i]=\bigcap_i f[A_i]$ | `hf : Bijective f`, любой I | `Set.image_iInter hf A` |
| То же равенство | `Injective f` и непустой I | результат №51.4; это не сигнатура `Set.image_iInter` |

## Множество значений и ограничение

| Формула | Имя |
|---|---|
| $y\in\operatorname{range}(f)\Longleftrightarrow\exists x,\ f(x)=y$ | `Set.mem_range` |
| $\operatorname{range}(f)=\beta\Longleftrightarrow\operatorname{Surjective}(f)$ | `Set.range_eq_univ`; полное множество в Lean — `univ` |
| $\operatorname{range}(g\circ f)=g[\operatorname{range}(f)]$ | `Set.range_comp g f` |
| $\forall x,y\in s,\ f(x)=f(y)\Rightarrow x=y$ | `Set.InjOn f s`; применение `hf hx hy hxy` |
| $\forall x\in s,\ f(x)\in u$ | `Set.MapsTo f s u`; применение `hf hx` |

## Обратные и выбор

В этом блоке $g:\beta\to\alpha$.

| Формула / действие | Lean |
|---|---|
| $\forall x,\ g(f(x))=x$ | `Function.LeftInverse g f` |
| $\forall y,\ f(g(y))=y$ | `Function.RightInverse g f` |
| Из левой обратной получить инъективность f | `hl.injective` |
| Из правой обратной получить сюръективность f | `hr.surjective` |
| $g\circ f=\operatorname{id}_{\alpha}$ | `hl.comp_eq_id` |
| Из $h:\exists x,\ P(x)$ выбрать x | `Classical.choose h` |
| Свойство выбранного x | `Classical.choose_spec h` |

## Разбор двух разных свидетелей

```lean
-- hy : y ∈ f '' s
rcases hy with ⟨x, hx, hxy⟩
-- x : α; hx : x ∈ s; hxy : f x = y

-- hy : y ∈ Set.range f
rcases hy with ⟨x, hxy⟩
-- У range нет отдельного условия x ∈ s.
```

Для запоминания в первую очередь: `image_subset_iff`, `preimage_image_eq`, `image_preimage_eq`, `image_inter`, `preimage_comp`, `image_comp`. Каждый раз воспроизводи условия, а не только имя.
