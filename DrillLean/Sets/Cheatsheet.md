# Читшит: множества

[Маршрут и пояснения](README.md) · Lean / mathlib 4.34.0.

Обозначения: $s,t,u\subseteq\alpha$, $x,a\in\alpha$, $A:I\to\operatorname{Set}(\alpha)$, $r\subseteq I$, $C\subseteq\operatorname{Set}(\alpha)$. В колонке вызова предполагаются подходящие гипотезы.

## Принадлежность: во что раскрывается цель

| Математика | Лемма | Содержание после раскрытия |
|---|---|---|
| $x\in\{y\mid P(y)\}$ | `Set.mem_setOf_eq` | $P(x)$ |
| $x\in s\cap t$ | `Set.mem_inter_iff` | $x\in s\land x\in t$ |
| $x\in s\cup t$ | `Set.mem_union` | $x\in s\lor x\in t$ |
| $x\in s\setminus t$ | `Set.mem_sdiff` | $x\in s\land x\notin t$ |
| $x\in s^c$ | `Set.mem_compl_iff` | $x\notin s$ |
| $x\in\{a\}$ | `Set.mem_singleton_iff` | $x=a$ |
| $x\in\operatorname{insert}(a,s)$ | `Set.mem_insert_iff` | $x=a\lor x\in s$ |
| $x\in\bigcup_i A_i$ | `Set.mem_iUnion` | $\exists i,\;x\in A_i$ |
| $x\in\bigcap_i A_i$ | `Set.mem_iInter` | $\forall i,\;x\in A_i$ |
| $x\in\bigcup_{i\in r}A_i$ | `Set.mem_iUnion₂` | $\exists i,\;i\in r\land x\in A_i$ |
| $x\in\bigcap_{i\in r}A_i$ | `Set.mem_iInter₂` | $\forall i,\;i\in r\Rightarrow x\in A_i$ |
| $x\in\bigcup C$ | `Set.mem_sUnion` | $\exists s\in C,\;x\in s$ |
| $x\in\bigcap C$ | `Set.mem_sInter` | $\forall s\in C,\;x\in s$ |

Последние две операции в Lean: `⋃₀ C`, `⋂₀ C`.

## Включения и равенства

| Утверждение | Имя / короткий вызов |
|---|---|
| $s\subseteq t\Longleftrightarrow\forall x\in s,\;x\in t$ | `Set.subset_def` |
| $s\subseteq t,\ t\subseteq u\Rightarrow s\subseteq u$ | `hst.trans htu` |
| $s\cap t\subseteq s$ / $s\cap t\subseteq t$ | `Set.inter_subset_left` / `Set.inter_subset_right` |
| $s\subseteq s\cup t$ / $t\subseteq s\cup t$ | `Set.subset_union_left` / `Set.subset_union_right` |
| $s\cup t\subseteq u\Longleftrightarrow(s\subseteq u\land t\subseteq u)$ | `Set.union_subset_iff` |
| $\{a\}\subseteq s\Longleftrightarrow a\in s$ | `Set.singleton_subset_iff` |
| $s=t$ из обоих включений | `Set.Subset.antisymm hst hts` |
| $s=t$ из $\forall x,\;x\in s\Longleftrightarrow x\in t$ | `Set.ext h` или `ext x` |
| $s\cap t=t\cap s$ / $s\cup t=t\cup s$ | `Set.inter_comm` / `Set.union_comm` |
| $(s\cap t)\cap u=s\cap(t\cap u)$ | `Set.inter_assoc` |
| $(s\cup t)\cup u=s\cup(t\cup u)$ | `Set.union_assoc` |
| $s\cup(t\cap u)=(s\cup t)\cap(s\cup u)$ | `Set.union_inter_distrib_left s t u` |
| $s\setminus t=s\cap t^c$ | `Set.sdiff_eq s t` |
| $(s\cup t)^c=s^c\cap t^c$ | `Set.compl_union s t` |

## Семейства

| Утверждение | Вызов |
|---|---|
| $(\forall i,\ A_i\subseteq s)\Rightarrow\bigcup_i A_i\subseteq s$ | `Set.iUnion_subset h` |
| $\bigcap_j A_j\subseteq A_i$ | `Set.iInter_subset A i` |
| $\bigcup C=\bigcup_{s\in C}s$ | `Set.sUnion_eq_biUnion` |
| $\bigcap C=\bigcap_{s\in C}s$ | `Set.sInter_eq_biInter` |

## Четыре рабочих шаблона

```lean
-- h : s ⊆ t, hx : x ∈ s
have ht : x ∈ t := h hx

-- hx : x ∈ ⋃ i, A i
rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩

-- hi : x ∈ A i; цель x ∈ ⋃ j, A j
exact Set.mem_iUnion.mpr ⟨i, hi⟩

-- hx : x ∈ ⋂ i, A i
have hj : x ∈ A j := Set.mem_iInter.mp hx j
```

Это отдельные фрагменты для подходящего контекста, а не один цельный файл.

Для $A\Longleftrightarrow B$ направление `.mp` — $A\Rightarrow B$, `.mpr` — $B\Rightarrow A$. Через `rw [lemma]` можно раскрыть эквивалентность в цели или гипотезе; `simp only [lemma]` также работает под кванторами.

## Проверка условий по памяти

- $\bigcup$ требует свидетеля индекса, $\bigcap$ — доказательство для каждого индекса.
- При расширении множества индексов объединение растёт, пересечение уменьшается.
- Для пустого типа индексов объединение пусто, пересечение равно `univ`.
- `Set α` и `Set (Set α)` — разные уровни: проверяй тип свидетеля.
- Непустота $s$ — существование $x\in s$, а не наличие выбранного элемента по умолчанию.
