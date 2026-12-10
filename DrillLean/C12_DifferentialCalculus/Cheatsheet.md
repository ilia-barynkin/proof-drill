# Сводка: производные и нормированные пространства

Справочник к [пояснениям и маршруту](README.md), Lean/mathlib `v4.34.0`. Имена доступны после `import Mathlib`, `open Set Function Filter Topology Asymptotics`. Для абстрактных `E F G` нужны `[NormedAddCommGroup E] [NormedSpace ℝ E]` и аналогичные структуры остальных пространств. Они задают норму, сложение и вещественное скалярное умножение; полнота указывается отдельно там, где нужна.

Каждая строка читается как «даны аргументы третьей колонки — применение леммы возвращает указанное утверждение». `hf` обозначает доказательство с явно указанным типом. Наличие функции `f` ещё не даёт ни `hf`, ни её дифференцируемости.

## Скалярная производная

Здесь `f g : ℝ → ℝ`, `x : ℝ`, `n : ℕ`. В `HasDerivAt f a x` аргумент `a` — значение производной, `x` — точка. Это утверждение типа `Prop`; `deriv f x` имеет тип `ℝ` и возвращает число, в том числе ноль по соглашению при отсутствии производной. В строках о Ролле и среднем значении `a b : ℝ` обозначают уже **концы интервала**, а не значения производных.

| Утверждение | Точное имя | Условия и короткий вызов |
|---|---|---|
| $(\sin)'(x)=\cos x$ | `Real.hasDerivAt_sin` | `Real.hasDerivAt_sin x` |
| Производная степенной функции | `hasDerivAt_pow` | `hasDerivAt_pow n x`; значение `↑n * x ^ (n-1)` |
| Производная $f^n$ | `HasDerivAt.pow` | `hf : HasDerivAt f a x`; `hf.pow n`; результат `↑n * f x ^ (n-1) * a` |
| Цепное правило | `HasDerivAt.comp` | `hg : HasDerivAt g b (f x)`, `hf : HasDerivAt f a x`; `hg.comp x hf`; значение `b * a` |
| Значение тотальной производной | `HasDerivAt.deriv` | `hf.deriv : deriv f x = a` |
| Дифференцируемость из производной | `HasDerivAt.differentiableAt` | `hf.differentiableAt` |
| Ноль при отсутствии производной | `deriv_zero_of_not_differentiableAt` | `h : ¬ DifferentiableAt ℝ f x`; `deriv_zero_of_not_differentiableAt h` |
| Ферма | `IsLocalMin.deriv_eq_zero` | `h : IsLocalMin f a`; `h.deriv_eq_zero`; отдельная дифференцируемость не нужна из-за соглашения для `deriv` |
| Ролль | `exists_deriv_eq_zero` | `hab : a < b`, `hc : ContinuousOn f (Icc a b)`, `heq : f a = f b`; `exists_deriv_eq_zero hab hc heq` |
| Среднее значение | `exists_deriv_eq_slope` | `hab : a < b`, `hc : ContinuousOn f (Icc a b)`, `hd : DifferentiableOn ℝ f (Ioo a b)`; `exists_deriv_eq_slope f hab hc hd`; равенство значений на концах не требуется |

В цепном правиле `hf` относится к внутренней функции в `x`, а `hg` — к внешней в **`f x`**. Поэтому `hg.comp x hf` доказывает `HasDerivAt (g ∘ f) (b * a) x`: подстановка аргументов согласует обе точки. Подмена `hg` производной внешней функции в произвольной другой точке не удовлетворит типу леммы.

## Нормы и операторная норма

Пусть `T : E →L[ℝ] F`, `x y : E`, `a M : ℝ`. `T` — объект с данными функции и доказательствами линейности/непрерывности. `T.cont : Continuous T` извлекает уже хранимое свойство; `T x : F` вычисляет значение. Норма `‖T‖` относится к оператору, а `‖T x‖` — к вектору.

| Утверждение | Точное имя | Условия и вызов |
|---|---|---|
| $\|x\|\ge0$ | `norm_nonneg` | `norm_nonneg x` |
| Треугольник | `norm_add_le`, `norm_sub_le` | `norm_add_le x y`, `norm_sub_le x y` |
| $\|a x\|=\lvert a\rvert\|x\|$ | `norm_smul` | `a : ℝ`, `x : E`; `norm_smul a x` |
| Полнота конечномерного пространства | `FiniteDimensional.complete` | Полное нетривиально нормированное поле `𝕜`, конечномерное нормированное `E`; `FiniteDimensional.complete 𝕜 E`; над `ℝ` достаточно `infer_instance` |
| Нетривиальность нормы поля | `NormedField.exists_one_lt_norm` | `[NontriviallyNormedField 𝕜]`; `NormedField.exists_one_lt_norm 𝕜` |
| Непрерывность линейного оператора | `ContinuousLinearMap.cont` | `T : E →L[ℝ] F`; `T.cont` |
| Линейность | `ContinuousLinearMap.map_add`, `ContinuousLinearMap.map_smul` | `T.map_add x y`, `T.map_smul a x` |
| $\|Tx\|\le\|T\|\|x\|$ | `ContinuousLinearMap.le_opNorm` | `T.le_opNorm x` |
| $\|T\|\le M$ | `ContinuousLinearMap.opNorm_le_bound` | `hM : 0 ≤ M`, `h : ∀ x, ‖T x‖ ≤ M * ‖x‖`; `T.opNorm_le_bound hM h` |

## Равномерная ограниченность: словарь условий

В этой таблице `g : ι → E →L[ℝ] F` — семейство операторов. Индекс `i : ι` выбирает оператор; `x : E` — его аргумент. `IsClosed s` и `x ∈ interior s` — утверждения о множестве и точке, а не сами множества. Строки описывают отдельные библиотечные результаты, не последовательность решения №128.

| Роль | Точное имя | Условия / вызов |
|---|---|---|
| Замкнутость пересечения | `isClosed_iInter` | `hs : ∀ i, IsClosed (s i)`; `isClosed_iInter hs` даёт `IsClosed (⋂ i, s i)`; счётность не нужна |
| Замкнутость неравенства | `isClosed_le` | Для `u v : E → ℝ`, `hu : Continuous u`, `hv : Continuous v` вызов `isClosed_le hu hv` доказывает `IsClosed {x \| u x ≤ v x}` |
| Натуральная верхняя граница | `exists_nat_ge` | `obtain ⟨n, hn⟩ := exists_nat_ge C` при `C : ℝ` |
| Бэр для покрытия | `nonempty_interior_of_iUnion_of_closed` | В полном метрическом непустом пространстве: `s : ℕ → Set E`, `hc : ∀ n, IsClosed (s n)`, `hcover : ⋃ n, s n = univ`; `nonempty_interior_of_iUnion_of_closed hc hcover` даёт непустую внутренность одного члена |
| Шар внутри открытого множества | `Metric.isOpen_iff` | `hs : IsOpen s`, `hx : x ∈ s`; `Metric.isOpen_iff.mp hs x hx` получает `∃ r > 0, Metric.ball x r ⊆ s` |
| Внутренность содержится в множестве | `interior_subset` | `hx : x ∈ interior s`; `interior_subset hx : x ∈ s` |
| Норма через оценку на оболочке | `ContinuousLinearMap.opNorm_le_of_shell` | Для `T : E →L[ℝ] F`, `r C k : ℝ`: `hr : 0 < r`, `hC : 0 ≤ C`, `hk : 1 < ‖k‖`, `hShell : ∀ x, r / ‖k‖ ≤ ‖x‖ → ‖x‖ < r → ‖T x‖ ≤ C * ‖x‖`; `ContinuousLinearMap.opNorm_le_of_shell (f := T) hr hC hk hShell` даёт `‖T‖ ≤ C` |
| Готовая теорема для сравнения | `banach_steinhaus` | `[CompleteSpace E]`, `h : ∀ x, ∃ C, ∀ i, ‖g i x‖ ≤ C`; `banach_steinhaus h`; в задании 128.4 её не вызываем |

## Асимптотика и Фреше

В первых трёх строках `l : Filter α`, `f` и `g` — функции на `α` в нормированные пространства, `C : ℝ`. `IsBigOWith C l f g` утверждает eventual-оценку `‖f x‖ ≤ C * ‖g x‖`. Для эквивалентности направление `.mp` переводит левое утверждение в правое, `.mpr` — обратно; аргументом служит доказательство соответствующей стороны.

| Утверждение | Точное имя | Направление / вызов |
|---|---|---|
| $O$ с фиксированной константой | `Asymptotics.isBigOWith_iff` | При `hbound : ∀ᶠ x in l, ‖f x‖ ≤ C * ‖g x‖` вызов `isBigOWith_iff.mpr hbound` доказывает `IsBigOWith C l f g`; `.mp` переводит доказанное `IsBigOWith` обратно в оценку |
| Существующая константа для $O$ | `Asymptotics.isBigO_iff_isBigOWith` | При `hbound : IsBigOWith C l f g` вызов `isBigO_iff_isBigOWith.mpr ⟨C, hbound⟩` доказывает `f =O[l] g`; свидетель — константа `C` |
| Любая положительная константа для $o$ | `Asymptotics.isLittleO_iff_forall_isBigOWith` | При `hsmall : f =o[l] g`, `hC : 0 < C` вызов `isLittleO_iff_forall_isBigOWith.mp hsmall hC` возвращает `IsBigOWith C l f g` |
| Малый остаток задаёт производную | `hasFDerivAt_iff_isLittleO` | `.mpr hResidual`; остаток `fun y ↦ f y - f x - L (y-x)` сравнивается с `fun y ↦ y-x` по `𝓝 x` |
| Оператор сам себе производная | `ContinuousLinearMap.hasFDerivAt` | `L.hasFDerivAt` |
| Значение производной Фреше | `HasFDerivAt.fderiv` | `hf.fderiv : fderiv ℝ f x = L` |
| Сумма | `HasFDerivAt.add` | `hf.add hg`; общие источник, цель и точка |
| Композиция | `HasFDerivAt.comp` | `hg.comp x hf`; внешняя производная взята в `f x`; оператор `M.comp L` |
| Пара | `HasFDerivAt.prodMk` | `hf.prodMk hg`; оператор `L.prod M` |

В строке о композиции нужны `f : E → F`, `g : F → G`, `L : E →L[ℝ] F`, `M : F →L[ℝ] G`, `hf : HasFDerivAt f L x` и `hg : HasFDerivAt g M (f x)`. Результат имеет оператор `M.comp L`, поскольку приращение сначала проходит через `L`, затем через `M`.

Для пары типы иные: `f : E → F` и `g : E → G` имеют общий источник, `L : E →L[ℝ] F` и `M : E →L[ℝ] G` действуют на одно приращение. При производных в одной точке `hf.prodMk hg` даёт производную функции `fun x ↦ (f x, g x)` с оператором `L.prod M`. Для суммы обе функции дополнительно должны иметь одно пространство значений.
## Гладкость и локальное обращение

`ContDiff ℝ n f` — утверждение о гладкости, `ContDiffAt ℝ n f x` — его вариант в точке. Общий порядок `n` имеет тип `WithTop ℕ∞`; в строке о критерии специально указан более узкий тип `ℕ∞`. Итерационная производная — многолинейный объект; гладкость формулирует его регулярность.

| Утверждение | Точное имя | Условия и вызов |
|---|---|---|
| Гладкость даёт непрерывность | `ContDiff.continuous` | `h.continuous`; любой порядок |
| Гладкость даёт дифференцируемость | `ContDiff.differentiable` | На текущей версии условие **`n ≠ 0`**; `h.differentiable hn` |
| Итерационные условия гладкости | `contDiff_iff_continuous_differentiable` | `n : ℕ∞`; непрерывность итераций для `m ≤ n`, дифференцируемость для `m < n`; параметр `ContDiff` приведён из `ℕ∞` |
| Строгая производная | `ContDiffAt.hasStrictFDerivAt` | Над `ℝ` или `ℂ` (библиотечно `RCLike`), `h : ContDiffAt ℝ n f x`, `hn : n ≠ 0`; `h.hasStrictFDerivAt hn` |
| Строгая ⇒ обычная | `HasStrictFDerivAt.hasFDerivAt` | `h.hasFDerivAt` |
| Обычная ⇒ на множестве | `HasFDerivAt.hasFDerivWithinAt` | `h.hasFDerivWithinAt`; произвольное `s` |
| Построить локальную обратную | `HasStrictFDerivAt.localInverse` | `[CompleteSpace E]`, `L : E ≃L[ℝ] F`, `h : HasStrictFDerivAt f (L : E →L[ℝ] F) a`; `h.localInverse f L a` |
| Обратимость слева около $a$ | `HasStrictFDerivAt.eventually_left_inverse` | В том же контексте: `h.eventually_left_inverse` |
| Обратимость справа около $f(a)$ | `HasStrictFDerivAt.eventually_right_inverse` | `h.eventually_right_inverse` |
| Значение обратной в $f(a)$ | `HasStrictFDerivAt.localInverse_apply_image` | `h.localInverse_apply_image` |
| Непрерывность обратной | `HasStrictFDerivAt.localInverse_continuousAt` | `h.localInverse_continuousAt` |
| Производная обратной — $L^{-1}$ | `HasStrictFDerivAt.to_localInverse` | `h.to_localInverse`; точка `f a`, оператор `(L.symm : F →L[ℝ] E)` |

В последних шести строках используется один контекст: `f : E → F`, `a : E`, изоморфизм `L : E ≃L[ℝ] F`, полнота `E` и `h : HasStrictFDerivAt f (L : E →L[ℝ] F) a`. Построение `h.localInverse f L a` возвращает функцию `F → E`; последующие строки возвращают **доказательства её свойств**. Левая и правая обратимость выполняются eventually на окрестностях `a` и `f a`, а не для всех аргументов.

Условия в таблицах относятся к выбранным формулировкам. Теорема о строгой производной не требует конечномерности, а локальное обращение требует полноты источника; конечномерность не следует добавлять автоматически. Указанные вызовы показывают, какие данные принимает лемма, но не заменяют проверку, что эти данные имеются в твоей задаче.
