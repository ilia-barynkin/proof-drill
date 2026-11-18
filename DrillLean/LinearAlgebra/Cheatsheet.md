# Линейная алгебра: типы, условия и имена

Справочник к [README.md](README.md). Основной контекст: `[Field K] [AddCommGroup V] [Module K V]`; такие же структуры даны на `W` и `U`. Скаляр `a : K` и вектор `v : V` имеют разные типы. Указаны достаточные условия уроков; полный тип через `#check` может допускать более общие модули или полулинейные отображения.

`V →ₗ[K] W` — структура линейного отображения, которую можно применять как функцию. `V ≃ₗ[K] W` дополнительно содержит обратную линейную функцию. Для `e : P ↔ Q` применение `e.mp` идёт от доказательства `P` к `Q`, `e.mpr` — в обратную сторону.

## Линейные отображения, произведения и суммы

В первых строках `a b : K`, `u v : V`, `f : V →ₗ[K] W`; в строках с `prod` и `coprod` типы функций заданы заново.

| Данные и математический смысл | Имя или вызов | Результат |
|---|---|---|
| Один скаляр и сумма векторов | `smul_add a u v` | `a • (u + v) = a • u + a • v` |
| Сумма скаляров и один вектор | `add_smul a b v` | `(a + b) • v = a • v + b • v` |
| Сохранение суммы линейной функцией | `f.map_add u v` (`map_add`) | `f (u + v) = f u + f v` |
| Сохранение скалярного умножения | `map_smul f a v` | `f (a • v) = a • f v` |
| Умножение на фиксированный скаляр | `LinearMap.lsmul K V a` | Оператор `V →ₗ[K] V`, действующий как `v ↦ a • v` |
| `h : Function.Bijective f` | `LinearEquiv.ofBijective f h` | Линейный изоморфизм `V ≃ₗ[K] W` |
| `f : U →ₗ[K] V`, `g : U →ₗ[K] W` | `f.prod g` (`LinearMap.prod`) | `U →ₗ[K] V × W`, значение `(f u, g u)` |
| `f : V →ₗ[K] U`, `g : W →ₗ[K] U` | `f.coprod g` (`LinearMap.coprod`) | `V × W →ₗ[K] U`, значение `f v + g w` |
| Те же `f,g` с общей целью | `LinearMap.coprod_inl f g`, `LinearMap.coprod_inr f g` | Композиции с включениями восстанавливают соответственно `f` и `g` |
| `A : ι → Type*`, пространства `A i`, `φ : ∀ i, U →ₗ[K] A i` | `LinearMap.pi φ` | Отображение `U →ₗ[K] (∀ i, A i)`, координата `i` равна `φ i u` |
| `[DecidableEq ι]`, `φ : ∀ i, A i →ₗ[K] W` | `DirectSum.toModule K ι W φ` | Отображение из `⨁ i, A i` в `W`; суммируются лишь ненулевые координаты |
| `[Fintype ι]`, пространства `A i` | `DirectSum.linearEquivFunOnFintype K ι A` | `(⨁ i, A i) ≃ₗ[K] (∀ i, A i)`; конечность делает всякий носитель конечным |

## Подпространства и факторы

Здесь `E F : Submodule K V`, `s t : Set V`, `x y : V`, `f : V →ₗ[K] W`. В строках про прообраз и фактор цели используется `Q : Submodule K W`. У подпространства `⊥` единственный вектор — ноль; оно не пусто.

| Данные и математический смысл | Имя или вызов | Результат |
|---|---|---|
| `hx : x ∈ E`, `hy : y ∈ E`, `a : K` | `E.add_mem hx (E.smul_mem a hy)` | Сначала доказательство `a • y ∈ E`, затем `x + a • y ∈ E` |
| `h : s ⊆ E` | `Submodule.span_le.mpr h` | `Submodule.span K s ≤ E` |
| `h : s ⊆ t` | `Submodule.span_mono h` | Включение линейных оболочек `s` и `t` |
| Оболочка объединения | `Submodule.span_union s t` | `span K (s ∪ t) = span K s ⊔ span K t`; `K` неявен |
| Свойство элементов оболочки | `Submodule.span_induction` | Требуются случаи исходного элемента, нуля, суммы и скаляра; общий предикат может зависеть от доказательства принадлежности |
| `hx : x ∈ E ⊔ F` | `Submodule.mem_sup.mp hx` | `∃ e ∈ E, ∃ z ∈ F, e + z = x`; направление равенства — к заданному `x` |
| `h : IsCompl E F` | `h.sup_eq_top`, `h.inf_eq_bot` | Доказательства `E ⊔ F = ⊤` и `E ⊓ F = ⊥` |
| Инъективность | `LinearMap.ker_eq_bot` | `f.ker = ⊥ ↔ Function.Injective f` |
| Сюръективность | `LinearMap.range_eq_top` | `f.range = ⊤ ↔ Function.Surjective f` |
| Прообраз, затем образ `Q` | `Submodule.map_comap_eq f Q` | `(Q.comap f).map f = f.range ⊓ Q` |
| Образ, затем прообраз `E` | `Submodule.comap_map_eq f E` | `(E.map f).comap f = E ⊔ f.ker` |
| Проекция `E.mkQ : V →ₗ[K] V ⧸ E` | `E.ker_mkQ`, `E.range_mkQ` | Ядро равно `E`, образ равен всему фактору |
| `h : E ≤ f.ker` | `E.liftQ f h` (`Submodule.liftQ`) | `V ⧸ E →ₗ[K] W` |
| `h : E ≤ Q.comap f` | `E.mapQ Q f h` (`Submodule.mapQ`) | `V ⧸ E →ₗ[K] W ⧸ Q` |
| Первая теорема об изоморфизме | `f.quotKerEquivRange` | `(V ⧸ f.ker) ≃ₗ[K] f.range` |

## Операторы и многочлены

Здесь `φ ψ : Module.End K V`, `a : K`, `v : V`. В кольце операторов `1` — тождественное отображение, `0` — нулевое; произведение означает композицию. Открытие `Polynomial` делает `X` доступным без полного имени.

| Данные и математический смысл | Имя или вызов | Результат |
|---|---|---|
| Произведение операторов | `Module.End.mul_eq_comp φ ψ` | `φ * ψ = φ.comp ψ`: сначала `ψ`, затем `φ` |
| Подстановка в переменную | `Polynomial.aeval_X φ` | `Polynomial.aeval φ (Polynomial.X : K[X]) = φ` |
| `f : V →ₗ[K] W`, `g : W →ₗ[K] U` | `LinearMap.ker_le_ker_comp f g` | `f.ker ≤ (g.comp f).ker`; порядок явных аргументов — сначала `f`, затем `g` |
| Определение собственного подпространства | `Module.End.eigenspace_def` | `φ.eigenspace a = LinearMap.ker (φ - a • 1)` |
| `hv : v ∈ φ.eigenspace a` | `Module.End.mem_eigenspace_iff.mp hv` | `φ v = a • v`; условие `v ≠ 0` здесь ещё не требуется |
| `[FiniteDimensional K V]` | `Module.End.hasEigenvalue_iff_isRoot` | `φ.HasEigenvalue a ↔ (minpoly K φ).IsRoot a` |
| `[FiniteDimensional K V]` | `φ.aeval_self_charpoly` | `Polynomial.aeval φ φ.charpoly = 0` как равенство операторов |

## Матрицы и базисы

Для матриц достаточно коммутативного кольца коэффициентов `R`; квадратные матрицы имеют один тип индексов `n` с `[Fintype n] [DecidableEq n]`. В строках о базисах снова используются пространства над полем `K`.

| Данные и математический смысл | Имя или вызов | Результат |
|---|---|---|
| `A : Matrix (Fin 2) (Fin 2) R` | `Matrix.det_fin_two A` | `A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0` |
| `A B : Matrix n n R` | `Matrix.det_mul A B` | `(A * B).det = A.det * B.det` |
| `h : IsUnit A.det` | `Matrix.invertibleOfIsUnitDet A h` | Структура `Invertible A`; над общим кольцом одного `A.det ≠ 0` недостаточно |
| `v : Fin m → R` | `Matrix.vandermonde v` | Матрица с элементом `v i ^ (j : ℕ)`; `i` выбирает точку, `j` — степень |
| `b : ι → V`, `hli : LinearIndependent K b`, `hsp : ⊤ ≤ span K (Set.range b)` | `Module.Basis.mk hli hsp` | Базис `Module.Basis ι K V` |
| `B : Module.Basis ι K V`, `v : V` | `B.linearCombination_repr v` | Восстановление `v` по конечному носителю его координат; конечность `ι` не требуется |
| Дополнительно `[Fintype ι]` | `B.sum_repr v` | `∑ i, B.repr v i • B i = v` |
| `u : ι → W`, индекс `i` | `B.constr_basis K u i` | `B.constr K u (B i) = u i` |
| `f g : V →ₗ[K] W`, `h : ∀ i, f (B i) = g (B i)` | `B.ext h` | Равенство линейных отображений `f = g` |
| `B : Module.Basis ι K V`, `C : Module.Basis κ K W`, `[Fintype ι] [Fintype κ] [DecidableEq ι]`, `f : V →ₗ[K] W` | `LinearMap.toMatrix_mulVec_repr B C f v` | Матрица `f`, умноженная на координаты `v` по `B`, даёт координаты `f v` по `C` |
| Те же `B,C`, дополнительно `[DecidableEq κ]`, конечный базис `D` пространства `U`, `g : W →ₗ[K] U` | `LinearMap.toMatrix_comp` | Матрица `g.comp f` равна произведению матрицы `g` на матрицу `f`; промежуточный базис `C` общий |

`Fintype ι` предоставляет конечное перечисление индексов, `DecidableEq ι` — проверку их равенства. Эти экземпляры обеспечивают операции с координатами и индексами; линейная независимость содержится в базисе отдельно.

## Размерность

`Module.finrank K V : ℕ` возвращает `0` и для бесконечного ранга, поэтому численные выводы требуют проверки конечномерности. `Module.rank K V : Cardinal` допускает бесконечные значения.

| Данные и математический смысл | Имя или вызов | Результат |
|---|---|---|
| `m : ℕ` | `Module.finrank_fin_fun K` | `Module.finrank K (Fin m → K) = m`; `m` выводится из цели |
| Поле над собой | `Module.finrank_self K` | `Module.finrank K K = 1` |
| Комплексные числа над вещественными | `Complex.finrank_real_complex` | `Module.finrank ℝ ℂ = 2` |
| `[Finite ι]`, `B : Module.Basis ι K V` | `B.finiteDimensional_of_finite` | Экземпляр `FiniteDimensional K V` |
| `[FiniteDimensional K V]` | `Module.finrank_pos_iff (R := K)` | Положительная размерность равносильна `Nontrivial V` |
| Конечномерное `V`, `E : Submodule K V` | `Submodule.finrank_le E` | `Module.finrank K E ≤ Module.finrank K V` |
| Конечномерные подпространства `E,F` | `Submodule.finrank_sup_add_finrank_inf_eq E F` | Размерность суммы плюс размерность пересечения равна сумме размерностей |
| Два базиса `B,C` одного пространства | `mk_eq_mk_of_basis B C` | Равенство мощностей индексных типов после `Cardinal.lift` |
| `[FiniteDimensional K V]` | `Module.finrank_eq_rank K V` | `(Module.finrank K V : Cardinal) = Module.rank K V` |
