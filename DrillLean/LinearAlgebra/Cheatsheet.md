# Линейная алгебра: точные имена

Обычный контекст: `[Field K] [AddCommGroup V] [Module K V]`, аналогично для `W`; `f : V →ₗ[K] W`. Это достаточные условия уроков, а не утверждение о минимальности условий каждой леммы. Многое работает над полукольцами и модулями; полный тип смотри через `#check`.

## Линейные карты, суммы, произведения

| Утверждение | Точное имя | Условия и короткое применение |
|---|---|---|
| $a(u+v)=au+av$ | `smul_add` | `smul_add a u v` |
| $(a+b)v=av+bv$ | `add_smul` | `add_smul a b v` |
| $f(u+v)=f(u)+f(v)$ | `map_add` | `map_add f u v` или `f.map_add u v` |
| $f(av)=af(v)$ | `map_smul` | `map_smul f a v` |
| Умножение на фиксированный скаляр как карта | `LinearMap.lsmul` | `LinearMap.lsmul K V a : V →ₗ[K] V` |
| Биективная линейная карта — изоморфизм | `LinearEquiv.ofBijective` | `LinearEquiv.ofBijective f h`; `h : Function.Bijective f` |
| Карта в произведение | `LinearMap.prod` | `f : U →ₗ[K] V`, `g : U →ₗ[K] W`; `f.prod g` |
| Карта из суммы | `LinearMap.coprod` | `f : V →ₗ[K] U`, `g : W →ₗ[K] U`; `f.coprod g` |
| Проверка на включениях | `LinearMap.coprod_inl`, `LinearMap.coprod_inr` | `LinearMap.coprod_inl f g`, `...inr f g` |
| Карта в семейство | `LinearMap.pi` | `φ : ∀ i, U →ₗ[K] A i`; `LinearMap.pi φ` |
| Карта из прямой суммы | `DirectSum.toModule` | `φ : ∀ i, A i →ₗ[K] W`; `DirectSum.toModule K ι W φ` |
| Конечная сумма равна произведению | `DirectSum.linearEquivFunOnFintype` | `[DecidableEq ι] [Fintype ι]`; `... K ι A` |

## Подпространства и факторы

| Утверждение | Точное имя | Условия и применение |
|---|---|---|
| Замкнутость по линейной комбинации | `Submodule.add_mem`, `Submodule.smul_mem` | `E.add_mem hx (E.smul_mem a hy)` |
| Минимальность оболочки | `Submodule.span_le` | `Submodule.span_le.mpr h` из `h : s ⊆ E` |
| Монотонность оболочки | `Submodule.span_mono` | `Submodule.span_mono h` из `h : s ⊆ t` |
| Оболочка объединения | `Submodule.span_union` | `Submodule.span_union s t` |
| Индукция по оболочке | `Submodule.span_induction` | Случаи: исходный элемент, нуль, сложение, скаляр; порядок смотри в типе |
| Элемент суммы — сумма элементов | `Submodule.mem_sup` | `.mp hx` даёт `∃ e∈E, ∃ f∈F, e+f=x`; направление последнего равенства существенно |
| Дополнительные подпространства | `IsCompl.sup_eq_top`, `IsCompl.inf_eq_bot` | `h.sup_eq_top`, `h.inf_eq_bot` из `h : IsCompl E F` |
| Инъективность через ядро | `LinearMap.ker_eq_bot` | `f.ker = ⊥ ↔ Function.Injective f`; `.mp h` |
| Сюръективность через образ | `LinearMap.range_eq_top` | `f.range = ⊤ ↔ Function.Surjective f` |
| Образ прообраза | `Submodule.map_comap_eq` | Результат `range f ⊓ F`; `rw [Submodule.map_comap_eq]` |
| Прообраз образа | `Submodule.comap_map_eq` | Результат `E ⊔ ker f`; `rw [Submodule.comap_map_eq]` |
| Ядро и образ проекции | `Submodule.ker_mkQ`, `Submodule.range_mkQ` | `E.ker_mkQ`, `E.range_mkQ` |
| Спуск на фактор | `Submodule.liftQ` | `h : E ≤ f.ker`; `E.liftQ f h` |
| Карта между факторами | `Submodule.mapQ` | `h : E ≤ F.comap f`; `E.mapQ F f h` |
| Первая теорема об изоморфизме | `LinearMap.quotKerEquivRange` | `f.quotKerEquivRange : (V ⧸ f.ker) ≃ₗ[K] f.range` |

## Операторы и многочлены

| Утверждение | Точное имя | Условия и применение |
|---|---|---|
| Произведение операторов — композиция | `Module.End.mul_eq_comp` | `φ ψ : Module.End K V`; `... φ ψ` |
| Подстановка X | `Polynomial.aeval_X` | `Polynomial.aeval_X φ` |
| Ядро композиции содержит ядро правой карты | `LinearMap.ker_le_ker_comp` | Порядок соответствует `f.comp g`; смотри тип перед применением |
| Собственное пространство — ядро | `Module.End.eigenspace_def` | `φ.eigenspace a = LinearMap.ker (φ-a•1)` |
| Уравнение собственного пространства | `Module.End.mem_eigenspace_iff` | `.mp h` из `h : v ∈ φ.eigenspace a` даёт `φ v = a • v` |
| Собственные значения — корни minpoly | `Module.End.hasEigenvalue_iff_isRoot` | `[FiniteDimensional K V]`; `φ.hasEigenvalue_iff_isRoot` |
| Кэли–Гамильтон | `LinearMap.aeval_self_charpoly` | `[FiniteDimensional K V]`; `φ.aeval_self_charpoly` |

## Матрицы и базисы

| Утверждение | Точное имя | Условия и применение |
|---|---|---|
| Определитель матрицы 2×2 | `Matrix.det_fin_two` | Коммутативное кольцо; `Matrix.det_fin_two A` |
| Мультипликативность det | `Matrix.det_mul` | Квадратные матрицы, `[Fintype n] [DecidableEq n]`; `Matrix.det_mul A B` |
| Обратимость из det | `Matrix.invertibleOfIsUnitDet` | `h : IsUnit A.det`; даёт `Invertible A`, а не просто неравенство |
| Матрица Вандермонда | `Matrix.vandermonde` | `v : Fin n → K`; элемент `(i,j)` равен `v i ^ (j : ℕ)` |
| Базис из независимости и порождения | `Module.Basis.mk` | `hli : LinearIndependent K b`, `hsp : ⊤ ≤ Submodule.span K (Set.range b)` |
| Восстановление из координат | `Module.Basis.linearCombination_repr` | `B.linearCombination_repr v`; произвольный индексный тип |
| Конечная формула координат | `Module.Basis.sum_repr` | `[Fintype ι]`; `B.sum_repr v` |
| Продолжение значений на базисе | `Module.Basis.constr_basis` | `B.constr_basis K u i` |
| Равенство карт по базису | `Module.Basis.ext` | `B.ext h`, где `h : ∀ i, f (B i)=g (B i)` |
| Матрица действует на координаты | `LinearMap.toMatrix_mulVec_repr` | Конечные базисы; `... B C f v`; сначала базис источника |
| Матрица композиции | `LinearMap.toMatrix_comp` | `toMatrix B D (g.comp f) = toMatrix C D g * toMatrix B C f` |

## Размерность

| Утверждение | Точное имя | Условия и применение |
|---|---|---|
| Размерность координатного пространства | `Module.finrank_fin_fun` | `Module.finrank_fin_fun K`, натуральное `n` выводится из цели |
| Поле над собой имеет размерность 1 | `Module.finrank_self` | `Module.finrank_self K` |
| Комплексная плоскость над ℝ | `Complex.finrank_real_complex` | `Module.finrank ℝ ℂ = 2` |
| Конечный базис даёт конечномерность | `Module.Basis.finiteDimensional_of_finite` | `[Finite ι]`; `B.finiteDimensional_of_finite` |
| Положительная размерность ↔ нетривиальность | `Module.finrank_pos_iff` | В курсе поле и `[FiniteDimensional K V]`; `finrank_pos_iff (R := K)` |
| Размерность подпространства ограничена | `Submodule.finrank_le` | Конечномерный V; `Submodule.finrank_le E` |
| Формула размерностей суммы/пересечения | `Submodule.finrank_sup_add_finrank_inf_eq` | Конечномерные E,F; `... E F` |
| Мощность индексов базиса не зависит от базиса | `mk_eq_mk_of_basis` | Два базиса; `mk_eq_mk_of_basis B C`; результат с `Cardinal.lift` |
| Согласованность finrank и rank | `Module.finrank_eq_rank` | Конечномерность; `Module.finrank_eq_rank K V` |
