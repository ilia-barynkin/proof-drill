# Logic — формы утверждений и оценки для пределов

Контекст: `import Mathlib`. Во всех фрагментах параметры объявляются явно. Таблица описывает сигнатуры и вызовы, не готовые доказательства упражнений.

## Построение и использование логических связок

| Математическое утверждение | Точное имя / синтаксис | Условия | Вызов |
|---|---|---|---|
| $P\land Q$ | `And.intro` | `hp : P`, `hq : Q` | `⟨hp, hq⟩` |
| $P\leftrightarrow Q$ | `Iff.intro` | `f : P → Q`, `g : Q → P` | `⟨f, g⟩` |
| Прямое / обратное направление ↔ | `Iff.mp`, `Iff.mpr` | `h : P ↔ Q` | `h.mp hp` / `h.mpr hq` |
| $P\lor Q$ из $P$ | `Or.inl` | `hp : P`, целевая Q известна | `Or.inl hp` |
| $P\lor Q$ из $Q$ | `Or.inr` | `hq : Q`, целевая P известна | `Or.inr hq` |
| $\exists x,P(x)$ | `Exists.intro` | `a : α`, `ha : P a` | `⟨a, ha⟩` |
| Из ¬∃ получить поточечное отрицание | `not_exists` | Произвольный тип, в том числе пустой | `not_exists.mp h` |
| Из ¬∀ получить контрпример | `Classical.not_forall` | Классическая логика | `Classical.not_forall.mp h` |
| Противоположный порядок невозможен | `not_lt_of_ge` | `h : a ≤ b` | `not_lt_of_ge h` доказывает `¬ b < a` |
| Строгое самонеравенство невозможно | `lt_irrefl` | Частичный/предпорядок | `lt_irrefl a` |

`intro`, `constructor`, `rcases`, `obtain`, `by_cases`, `by_contra`, `push Not`, `contrapose!` — тактики. В новой версии используем именно синтаксис `push Not`; знание старого имени не заменяет проверку текущего файла.

## Функции

| Свойство / утверждение | Точное имя | Контекст | Короткое использование |
|---|---|---|---|
| $a\le b\Rightarrow f(a)\le f(b)$ | `Monotone` | `hf : Monotone f`, `hab : a ≤ b` | `hf hab` |
| Монотонность композиции | `Monotone.comp` | `hg : Monotone g`, `hf : Monotone f` | `hg.comp hf` для `g ∘ f` |
| Равные значения дают равные аргументы | `Function.Injective` | `hf : Function.Injective f` | `hf hvalues` |
| У каждого значения есть прообраз | `Function.Surjective` | `hf : Function.Surjective f` | `hf y` имеет тип `∃ x, f x = y` |
| Сокращение ненулевого множителя | `mul_left_cancel₀` | В уроках ℝ, `hc : c ≠ 0` | `mul_left_cancel₀ hc h` |
| Сложение оценок | `add_le_add` | `ha : a ≤ b`, `hc : c ≤ d` | `add_le_add ha hc` |
| Умножение на неотрицательный множитель слева | `mul_le_mul_of_nonneg_left` | `h : a ≤ b`, `hc : 0 ≤ c` | `mul_le_mul_of_nonneg_left h hc` |

`Upper`, `Lower`, `EvenFn`, `OddFn`, `TwoSquares`, `Converges` — локальные учебные определения, а не глобальные имена mathlib. Смотри namespace соответствующего урока. `EvenFn f` здесь использует $f(-x)=f(x)$; у источника может быть обратная ориентация того же равенства.

## Модуль, альтернативы, пределы

| Утверждение | Точное имя | Условия | Вызов |
|---|---|---|---|
| $\lvert x\rvert <r\iff-r<x\land x<r$ | `abs_lt` | В уроках `x r : ℝ`; положительность r в формулу отдельно не добавляется | `abs_lt.mp h` |
| $\lvert x\rvert =x$ | `abs_of_nonneg` | `hx : 0 ≤ x` | `abs_of_nonneg hx` |
| $\lvert x\rvert =-x$ | `abs_of_neg` | `hx : x < 0` | `abs_of_neg hx` |
| $xy=0\Rightarrow x=0\lor y=0$ | `mul_eq_zero` | `NoZeroDivisors`; в уроках ℝ | `mul_eq_zero.mp h` |
| $x<0\lor x=0\lor0<x$ | `lt_trichotomy` | Линейный порядок | `lt_trichotomy x 0` |
| $\lvert x+y\rvert \le\lvert x\rvert +\lvert y\rvert $ | `abs_add_le` | `x y : ℝ` | `abs_add_le x y` |
| $\lvert xy\rvert =\lvert x\rvert \lvert y\rvert $ | `abs_mul` | `x y : ℝ` | `abs_mul x y` |
| $0<\lvert x\rvert \iff x\ne0$ | `abs_pos` | `x : ℝ` | `abs_pos.mpr hx` |
| $x-y\ne0\iff x\ne y$ | `sub_ne_zero` | В уроках ℝ | `sub_ne_zero.mpr hxy` |
| $N\le\max(N,M)$ | `le_max_left` | `N M : ℕ` | `le_max_left N M` |
| $M\le\max(N,M)$ | `le_max_right` | `N M : ℕ` | `le_max_right N M` |
| $0<\varepsilon/B$ | `div_pos` | `hε : 0 < ε`, `hB : 0 < B` | `div_pos hε hB` |
| $cx<cy$ | `mul_lt_mul_of_pos_left` | `h : x < y`, `hc : 0 < c` | `mul_lt_mul_of_pos_left h hc` |

Точная учебная форма предела:

```lean
def Converges (s : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε
```

При `hs : Converges s a` и `hδ : 0 < δ` выражение `hs δ hδ` имеет тип
`∃ N, ∀ n ≥ N, |s n-a| < δ`. Значение `δ` выбираешь до извлечения `N`; нельзя задним числом позволить ему зависеть от произвольного `n`.

[Маршрут и повторение](README.md).
