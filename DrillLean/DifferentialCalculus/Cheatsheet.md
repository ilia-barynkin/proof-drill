# Сводка: производные и нормированные пространства

Проверено на Lean/mathlib `v4.34.0`. Контекст примеров: `import Mathlib`, `open Set Function Filter Topology Asymptotics`. Для абстрактных $E,F,G$: `[NormedAddCommGroup E] [NormedSpace ℝ E]` и аналогично для остальных пространств. Ниже даны достаточные условия выбранных вызовов; математически минимальные условия могут отличаться.

## Скалярная производная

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
| Среднее значение | `exists_deriv_eq_slope` | Дополнительно `hd : DifferentiableOn ℝ f (Ioo a b)`; `exists_deriv_eq_slope f hab hc hd` |

## Нормы и операторная норма

| Утверждение | Точное имя | Условия и вызов |
|---|---|---|
| $\|x\|\ge0$ | `norm_nonneg` | `norm_nonneg x` |
| Треугольник | `norm_add_le`, `norm_sub_le` | `norm_add_le x y`, `norm_sub_le x y` |
| $\|a x\|=|a|\|x\|$ | `norm_smul` | `a : ℝ`, `x : E`; `norm_smul a x` |
| Полнота конечномерного пространства | `FiniteDimensional.complete` | Полное нетривиально нормированное поле `𝕜`, конечномерное нормированное `E`; `FiniteDimensional.complete 𝕜 E`; над `ℝ` достаточно `infer_instance` |
| Нетривиальность нормы поля | `NormedField.exists_one_lt_norm` | `[NontriviallyNormedField 𝕜]`; `NormedField.exists_one_lt_norm 𝕜` |
| Непрерывность линейного оператора | `ContinuousLinearMap.cont` | `T : E →L[ℝ] F`; `T.cont` |
| Линейность | `ContinuousLinearMap.map_add`, `ContinuousLinearMap.map_smul` | `T.map_add x y`, `T.map_smul a x` |
| $\|Tx\|\le\|T\|\|x\|$ | `ContinuousLinearMap.le_opNorm` | `T.le_opNorm x` |
| $\|T\|\le M$ | `ContinuousLinearMap.opNorm_le_bound` | `hM : 0 ≤ M`, `h : ∀ x, ‖T x‖ ≤ M * ‖x‖`; `T.opNorm_le_bound hM h` |

## Банах–Штейнгауз: инструменты реконструкции

| Роль | Точное имя | Условия / вызов |
|---|---|---|
| Замкнутость пересечения | `isClosed_iInter` | `isClosed_iInter fun i ↦ ...`; счётность здесь не нужна |
| Замкнутость неравенства | `isClosed_le` | Две непрерывные вещественные функции; `isClosed_le (g i).cont.norm continuous_const` |
| Натуральная верхняя граница | `exists_nat_ge` | `obtain ⟨n, hn⟩ := exists_nat_ge C` при `C : ℝ` |
| Бэр для покрытия | `nonempty_interior_of_iUnion_of_closed` | Полное метрическое непустое пространство, замкнутые уровни, их счётное объединение `univ`; `... hc hcover` |
| Шар внутри открытого множества | `Metric.isOpen_iff` | `Metric.isOpen_iff.mp isOpen_interior x hx` |
| Внутренность содержится в множестве | `interior_subset` | `interior_subset hx` |
| Норма через оценку на оболочке | `ContinuousLinearMap.opNorm_le_of_shell` | `hr : 0 < r`, `hC : 0 ≤ C`, `hk : 1 < ‖k‖`; затем оценка `‖T x‖ ≤ C * ‖x‖` для `r / ‖k‖ ≤ ‖x‖` и `‖x‖ < r`; `... hr hC hk hShell` |
| Готовая теорема для сравнения | `banach_steinhaus` | `[CompleteSpace E]`, `h : ∀ x, ∃ C, ∀ i, ‖g i x‖ ≤ C`; `banach_steinhaus h`; в задании 125.4 её не вызываем |

## Асимптотика и Фреше

| Утверждение | Точное имя | Направление / вызов |
|---|---|---|
| $O$ с фиксированной константой | `Asymptotics.isBigOWith_iff` | `.mpr h` переводит eventual-оценку в `IsBigOWith C l f g`; `.mp h` обратно |
| Существующая константа для $O$ | `Asymptotics.isBigO_iff_isBigOWith` | `.mpr ⟨C, hC⟩` |
| Любая положительная константа для $o$ | `Asymptotics.isLittleO_iff_forall_isBigOWith` | `(.mp h) hC`, где `hC : 0 < C` |
| Малый остаток задаёт производную | `hasFDerivAt_iff_isLittleO` | `.mpr hResidual`; остаток `fun y ↦ f y - f x - L (y-x)` сравнивается с `fun y ↦ y-x` по `𝓝 x` |
| Оператор сам себе производная | `ContinuousLinearMap.hasFDerivAt` | `L.hasFDerivAt` |
| Значение производной Фреше | `HasFDerivAt.fderiv` | `hf.fderiv : fderiv ℝ f x = L` |
| Сумма | `HasFDerivAt.add` | `hf.add hg`; общие источник, цель и точка |
| Композиция | `HasFDerivAt.comp` | `hg.comp x hf`; внешняя производная взята в `f x`; оператор `M.comp L` |
| Пара | `HasFDerivAt.prodMk` | `hf.prodMk hg`; оператор `L.prod M` |

## Гладкость и локальное обращение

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

Условия в таблицах относятся к выбранным формулировкам и контексту курса. Например, теорема о строгой производной не требует конечномерности, а локальное обращение требует полноты источника. Не добавляй конечномерность автоматически.
