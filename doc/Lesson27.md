# Урок 27. Единственность непрерывного продолжения

[Исходный файл Lean](../DrillLean/Lesson27.lean)

Пусть $f,g\colon\mathbb R\to\mathbb R$ непрерывны в точке $a$. Если $f(x)=g(x)$ во всех остальных точках $x\ne a$, то и $f(a)=g(a)$. Чтобы сравнить эти два значения, в уроке строится конкретная последовательность $u_n\to a$, у которой $u_n\ne a$ для каждого $n$.

Фрагменты Lean читаются в контексте начала урока с `import Mathlib`, `open Filter` и `open scoped Topology`.

## От непрерывности к пределу

Непрерывность $f$ в $a$ позволяет перейти к пределу вдоль **уже заданной** последовательности.

$$
f\text{ непрерывна в }a,\qquad \lim_{n\to\infty}u_n=a
\quad\Longrightarrow\quad
\lim_{n\to\infty}(f\circ u)(n)=f(a).
$$

В Lean гипотезы здесь — `hf : ContinuousAt f a` и `hu : Tendsto u atTop (𝓝 a)`. Запись `hf.tendsto.comp hu` даёт `Tendsto (f ∘ u) atTop (𝓝 (f a))`, то есть предел композиции $f\circ u$. Обратный переход по последовательному критерию требовал бы проверить условие для **каждой** последовательности, сходящейся к $a$. В этом уроке используется только прямой переход.

В задании 1 разрешается взять из mathlib готовый предел

$$
\lim_{n\to\infty}\frac{1}{n+1}=0.
$$

Так выглядит утверждение леммы для вещественных чисел.

```lean
example : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
```

Выражение `(n : ℝ)` переводит натуральный индекс в $\mathbb R$ перед делением. В теореме `rational_sequence_limit` из урока 25 этот предел дан гипотезой `hlim`. Здесь его даёт лемма mathlib. [Сигнатура в Lesson25.lean](../DrillLean/Lesson25.lean#L181-L185)

Для единственности предела используй `tendsto_nhds_unique`. Если `hb : Tendsto u atTop (𝓝 b)` и `hc : Tendsto u atTop (𝓝 c)`, то `tendsto_nhds_unique hb hc` даёт $b=c$. В обеих гипотезах должна стоять одна и та же последовательность. Точные типы обеих лемм можно посмотреть в Lean.

```lean
#check tendsto_one_div_add_atTop_nhds_zero_nat
#check tendsto_nhds_unique
```

Чтобы доказать равенство функций, тактика `funext x` переводит цель в равенство их значений при произвольном $x$. Для разбора ветвей `if` используй `by_cases`. Сигнатуры и доказательства упражнений предлагается составить самостоятельно.

## Пример. Предел вдоль данной последовательности

Пусть $f\colon\mathbb R\to\mathbb R$ непрерывна в $a$, а $u\colon\mathbb N\to\mathbb R$ — данная последовательность. Из $u_n\to a$ следует

$$
\lim_{n\to\infty}f(u_n)=f(a).
$$

Так выглядит пример из исходного файла.

```lean
example (f : ℝ → ℝ) (a : ℝ) (u : ℕ → ℝ)
    (hf : ContinuousAt f a)
    (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun n => f (u n)) atTop (𝓝 (f a)) := by
  exact hf.tendsto.comp hu
```

Здесь `fun n => f (u n)` — та же композиция $f\circ u$, записанная через её значение при $n$. Гипотеза `hf` относится к внешней функции $f$, поэтому в `hf.tendsto.comp hu` она стоит слева от `.comp`.

## Упражнения

В следующих блоках `sorry` оставляет место для твоего доказательства. Для 1a показана сигнатура по условию комментария. В исходнике задания 1b, 2 и 3 целиком даны в комментариях, а здесь рядом с ними приведена возможная запись на Lean.

### Упражнение 1a. `approach_off_point_limit`

Пусть $a\in\mathbb R$. Задай последовательность $u\colon\mathbb N\to\mathbb R$ формулой

$$
u_n=a+\frac{1}{n+1}.
$$

Докажи, что $\displaystyle\lim_{n\to\infty}u_n=a$. Назови теорему `approach_off_point_limit`.

```lean
theorem approach_off_point_limit (a : ℝ) :
    Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
  sorry
```

Последовательность записана прямо в первом аргументе `Tendsto`. У теоремы один параметр $a$.

**Подсказка.** Можно использовать готовый предел $\displaystyle\lim_{n\to\infty}\frac{1}{n+1}=0$.

**Почему сигнатура выше отличается от исходной.** В начатой в файле теореме `(u := fun n : ℕ => a + 1 / (↑n + 1))` — дополнительный параметр со значением по умолчанию. Вызывающий может подставить *любую* последовательность $u$. Тогда пришлось бы доказывать $u_n\to a$ даже при $u_n=a+1$ для всех $n$. В формулировке из комментария $u$ задана однозначно.

### Упражнение 1b. `approach_off_point_ne`

Для той же последовательности $u_n=a+\frac{1}{n+1}$ докажи

$$
\forall n\in\mathbb N,\qquad u_n\ne a.
$$

Назови теорему `approach_off_point_ne`.

```lean
theorem approach_off_point_ne (a : ℝ) :
    ∀ n : ℕ, a + 1 / ((n : ℝ) + 1) ≠ a := by
  sorry
```

**Подсказка.** Здесь достаточно алгебры и положительности знаменателя $n+1>0$.

### Упражнение 2. `continuous_extension_unique`

Пусть $f,g\colon\mathbb R\to\mathbb R$ непрерывны в точке $a\in\mathbb R$. Известно, что

$$
\forall x\in\mathbb R,\qquad x\ne a\;\Longrightarrow\; f(x)=g(x).
$$

Докажи, что $f(a)=g(a)$.

```lean
theorem continuous_extension_unique (f g : ℝ → ℝ) (a : ℝ)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (heq : ∀ x : ℝ, x ≠ a → f x = g x) :
    f a = g a := by
  sorry
```

**Подсказка.** Возьми последовательность из упражнения 1. Поскольку $u_n\ne a$ для каждого $n$, гипотеза `heq` даёт $f(u_n)=g(u_n)$. Используй непрерывность $f$ и $g$, чтобы получить пределы вдоль этой последовательности, как в примере. Затем примени единственность предела.

### Замена значения функции в одной точке

В Lean функция `pointOverride f a c` получается из $f$ заменой значения в точке $a$ на $c$. Обозначим её через $h$.

$$
h(x)=\begin{cases}
c, & x=a,\\
f(x), & x\ne a.
\end{cases}
$$

В исходном файле эти две ветви задаёт `if x = a then c else f x`. В версии Lean этого проекта для определения требуется пометка `noncomputable`, потому что выбор ветви зависит от проверки равенства произвольных вещественных чисел, а `Real.decidableEq` не имеет вычислимой реализации.

```lean
noncomputable def pointOverride (f : ℝ → ℝ) (a c x : ℝ) : ℝ :=
  if x = a then c else f x
```

Когда записано `pointOverride f a c`, остаётся один аргумент $x$, поэтому всё выражение обозначает функцию $h\colon\mathbb R\to\mathbb R$.

### Упражнение 3. `point_override_continuous_iff`

Пусть $f\colon\mathbb R\to\mathbb R$, $a,c\in\mathbb R$ и $f$ непрерывна в $a$. Для введённой выше функции $h$ докажи эквивалентность

$$
h\text{ непрерывна в }a\quad\Longleftrightarrow\quad c=f(a).
$$

```lean
theorem point_override_continuous_iff (f : ℝ → ℝ) (a c : ℝ)
    (hf : ContinuousAt f a) :
    ContinuousAt (pointOverride f a c) a ↔ c = f a := by
  sorry
```

**Подсказка.** Для направления $(\Rightarrow)$ используй упражнение 2. Для направления $(\Leftarrow)$ при $c=f(a)$ достаточно доказать $h=f$ через `funext x`. Команда `by_cases hx : x = a` разбирает два случая, $x=a$ и $x\ne a$. Последовательный критерий непрерывности в обратную сторону здесь не требуется.
