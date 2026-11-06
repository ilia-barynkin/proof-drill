# Bridge 02. Непрерывность в точке, непрерывность на всей прямой и предел

[Исходный файл Lean](../DrillLean/Bridge/Bridge02_Continuity.lean)

## Три утверждения о сходимости и непрерывности

Пусть $u\colon\mathbb N\to\mathbb R$ — последовательность, $f\colon\mathbb R\to\mathbb R$ — функция, $a\in\mathbb R$.

| В Lean | Как читать |
|---|---|
| `Tendsto u atTop (𝓝 a)` | $\displaystyle\lim_{n\to\infty}u_n=a$. |
| `ContinuousAt f a` | $f$ непрерывна **в данной точке** $a$, то есть $\displaystyle\lim_{x\to a}f(x)=f(a)$. |
| `Continuous f` | $f$ непрерывна **в каждой точке** $a\in\mathbb R$. |

`ContinuousAt f a` по определению означает `Tendsto f (𝓝 a) (𝓝 (f a))`. Первый фильтр — окрестности точки $a$, второй — окрестности её образа $f(a)$. Стрелка между фильтрами выражает эту сходимость.

$$
\mathcal N(a)\xrightarrow{\,f\,}\mathcal N(f(a))
\quad\Longleftrightarrow\quad
\forall V\in\mathcal N(f(a)),\quad f^{-1}(V)\in\mathcal N(a).
$$

Здесь $f^{-1}(V)$ — прообраз множества $V$. Условие справа говорит, что для каждой окрестности $V$ точки $f(a)$ все $x$ из некоторой окрестности $a$ попадают под действием $f$ в $V$. Если дано `hf : ContinuousAt f a`, то `hf.tendsto` даёт это утверждение в форме `Tendsto`.

### Композиция

У гипотез `hu : Tendsto u atTop (𝓝 a)` и `hf : ContinuousAt f a` совпадает промежуточный фильтр $\mathcal N(a)$.

$$
\begin{aligned}
\mathbb N &\xrightarrow{\,u\,} \mathbb R
          &&\xrightarrow{\,f\,} \mathbb R \\
\mathrm{atTop} &\xrightarrow{\,u\,} \mathcal N(a)
          &&\xrightarrow{\,f\,} \mathcal N(f(a)).
\end{aligned}
$$

В выражении `hf.tendsto.comp hu` слева от `.comp` стоит предел **внешней** функции $f$, справа — предел **внутренней** последовательности $u$. Тип результата `Tendsto (f ∘ u) atTop (𝓝 (f a))` читается как

$$
\lim_{n\to\infty}(f\circ u)(n)=\lim_{n\to\infty}f(u_n)=f(a).
$$

### Обратный переход

Чтобы доказать непрерывность $f$ в $a$ по последовательностям, нужно установить результат **для любой** $u$, сходящейся к $a$. На $\mathbb R$ лемма `tendsto_nhds_iff_seq_tendsto` с целевым значением $f(a)$ даёт

$$
f\text{ непрерывна в }a
\quad\Longleftrightarrow\quad
\forall u\colon\mathbb N\to\mathbb R,\quad
\left(\lim_{n\to\infty}u_n=a
\;\Longrightarrow\;
\lim_{n\to\infty}f(u_n)=f(a)\right).
$$

### Равенство в окрестности точки

Для Lesson26–27 важно различать две записи. На вещественной прямой их можно раскрыть через радиус окрестности.

| В Lean | Где должны совпадать $f$ и $g$ |
|---|---|
| `f =ᶠ[𝓝 a] g` | В **обычной** окрестности. Существует радиус $r>0$, для которого $f(x)=g(x)$ при всех $x$ с $\lvert x-a\rvert<r$. Сюда входит $x=a$. |
| `f =ᶠ[𝓝[≠] a] g` | В **проколотой** окрестности. Существует радиус $r>0$, для которого $f(x)=g(x)$ при всех $x$ с $0<\lvert x-a\rvert<r$. |

В привычной формуле $\lim_{x\to a}f(x)=f(a)$ предел обычно берут по проколотой окрестности. Почему здесь можно вернуть точку $a$? При $x=a$ оценка $\lvert f(x)-f(a)\rvert<\varepsilon$ уже выполнена для любого $\varepsilon>0$, поскольку левая часть равна нулю.

Лемма `ContinuousAt.congr` использует первую строку. Если `hf : ContinuousAt f a` и `h : f =ᶠ[𝓝 a] g`, то `hf.congr h` доказывает `ContinuousAt g a`. Если функции совпадают всюду вне $a$, а $f(a)\ne g(a)$, выполняется только вторая строка.

Точные типы лемм из исходника можно посмотреть командами

```lean
#check ContinuousAt.tendsto
#check Continuous.continuousAt
#check continuous_iff_continuousAt
#check tendsto_nhds_iff_seq_tendsto
```

## Примеры

### Пример 1. Непрерывность в точке как предел по окрестностям

У цели `ContinuousAt f a ↔ Tendsto f (𝓝 a) (𝓝 (f a))` обе стороны после раскрытия определения совпадают. Поэтому `Iff.rfl` доказывает эту эквивалентность.

### Пример 2. Композиция непрерывной функции и сходящейся последовательности

Если $u_n\to a$ и $f$ непрерывна в $a$, то $f(u_n)\to f(a)$. Здесь последовательность $u$ дана заранее. В `hf.tendsto.comp hu` гипотеза `hu` относится именно к этой $u$.

### Пример 3. От непрерывности в каждой точке к глобальной непрерывности

`h : ∀ a : ℝ, ContinuousAt f a` пробегает **точки** $a\in\mathbb R$. Из этой гипотезы `continuous_iff_continuousAt.mpr h` получает `Continuous f`, то есть непрерывность на всей прямой.

### Пример 4. От всех последовательностей к непрерывности в точке

Точка $a$ фиксирована, а `h : ∀ u : ℕ → ℝ, …` пробегает **все последовательности**. Гипотеза превращает каждое $u_n\to a$ в $f(u_n)\to f(a)$. Применяя последовательный критерий справа налево (`.mpr`), получаем непрерывность $f$ в $a$. Тот же переход в упражнении `quotient_continuous_at` урока 25 записан через `rw [tendsto_nhds_iff_seq_tendsto]` и `intro u hu`. [Доказательство в Lesson25](../DrillLean/Lesson25.lean#L147-L155)

## Упражнения

### Упражнение 1. `global_continuity_sends_limits`

Пусть $f\colon\mathbb R\to\mathbb R$, $u\colon\mathbb N\to\mathbb R$, $a\in\mathbb R$.

| В Lean | Как читать |
|---|---|
| `hf : Continuous f` | $f$ непрерывна на всей прямой. |
| `hu : Tendsto u atTop (𝓝 a)` | $\displaystyle\lim_{n\to\infty}u_n=a$. |
| Цель · `Tendsto (fun n => f (u n)) atTop (𝓝 (f a))` | $\displaystyle\lim_{n\to\infty}f(u_n)=f(a)$. |

**Подсказка.** Сначала получи `ContinuousAt f a`, затем примени композицию пределов. В примере 2 непрерывность в точке $a$ уже была дана.

### Упражнение 2. `seq_rule_implies_global_continuity`

Пусть $f\colon\mathbb R\to\mathbb R$. Дана одна гипотеза с двумя кванторами.

```lean
ha : ∀ a : ℝ, ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 a) →
  Tendsto (f ∘ u) atTop (𝓝 (f a))
```

$$
\forall a\in\mathbb R,\quad
\forall u\colon\mathbb N\to\mathbb R,\quad
\left(\lim_{n\to\infty}u_n=a
\;\Longrightarrow\;
\lim_{n\to\infty}f(u_n)=f(a)\right).
$$

Цель `Continuous f` требует доказать непрерывность $f$ на всей прямой.

**Подсказка.** Для фиксированного $a$ используй **внутренний** квантор $\forall u$, чтобы получить непрерывность в $a$. **Внешний** квантор $\forall a$ позволяет сделать это для каждой точки.

### Упражнение 3. `continuous_composition_at_point`

Пусть $f,g\colon\mathbb R\to\mathbb R$ и $a\in\mathbb R$.

| В Lean | Как читать |
|---|---|
| `hf : ContinuousAt f a` | $f$ непрерывна в $a$. |
| `hg : ContinuousAt g (f a)` | $g$ непрерывна в $f(a)$. |
| Цель · `ContinuousAt (fun x => g (f x)) a` | $g\circ f$ непрерывна в $a$, то есть $\displaystyle\lim_{x\to a}g(f(x))=g(f(a))$. |

**Подсказка.** Выбери один из двух способов.

- Примени `Tendsto.comp` к трём фильтрам $\mathcal N(a)\xrightarrow{f}\mathcal N(f(a))\xrightarrow{g}\mathcal N(g(f(a)))$.
- Воспользуйся леммой `ContinuousAt.comp'`. Её тип можно посмотреть командой `#check ContinuousAt.comp'`.

Оба способа обходятся без $\varepsilon$–$\delta$-рассуждений и предельных оценок.

### Упражнение 4. `sequence_with_replaced_prefix`

Пусть $f\colon\mathbb R\to\mathbb R$, $u,v\colon\mathbb N\to\mathbb R$, $a\in\mathbb R$.

| В Lean | Как читать |
|---|---|
| `hf : ContinuousAt f a` | $f$ непрерывна в $a$. |
| `hu : Tendsto u atTop (𝓝 a)` | $\displaystyle\lim_{n\to\infty}u_n=a$. |
| `huv : u =ᶠ[atTop] v` | $\exists N\in\mathbb N,\;\forall n\ge N,\;u_n=v_n$. |
| Цель · `Tendsto (fun n => f (v n)) atTop (𝓝 (f a))` | $\displaystyle\lim_{n\to\infty}f(v_n)=f(a)$. |

**Подсказка.** Здесь вместе работают равенство на хвосте из [Bridge 01](Bridge01_Filter_Tendsto.md) и композиция из этого урока. Переход к $\varepsilon$–$N$-определению не требуется.
