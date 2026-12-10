# Группы и кольца: типы, условия и имена

Этот справочник дополняет [README.md](README.md). В столбце «Результат» указано, что получится после применения имени к перечисленным данным. `#check` показывает полный тип, в том числе неявные параметры; приведённые условия достаточны для курса, хотя библиотечная лемма иногда обобщена.

Если `e : P ↔ Q` — доказательство эквивалентности утверждений, то `e.mp : P → Q`, а `e.mpr : Q → P`. Эти операции используют уже доказанную эквивалентность. `noncomputable` у конструкции изоморфизма допускает невычислимый выбор обратной функции, не отменяя проверки её законов.

## Гомоморфизмы и подгруппы

Здесь `[Group G] [Group H] [Group K]`, `S T : Subgroup G`, `U : Subgroup H`, `f : G →* H`. Элементы `x,y` источника имеют тип `G`; элемент цели обозначен `z : H`. `hx : x ∈ S` и `hy : y ∈ S` — доказательства, а не сами элементы.

| Данные и математический смысл | Имя или вызов | Результат |
|---|---|---|
| Гомоморфизм сохраняет произведение | `f.map_mul x y` (`MonoidHom.map_mul`) | Доказательство `f (x * y) = f x * f y`; для этого закона достаточно моноидов |
| Гомоморфизм сохраняет обратный | `f.map_inv x` (`MonoidHom.map_inv`) | `f (x⁻¹) = (f x)⁻¹` |
| Дополнительно `h : Function.Bijective f` | `MulEquiv.ofBijective f h` | Изоморфизм `G ≃* H`; конструкция использует выбор обратного |
| Даны `hx`, `hy` | `S.mul_mem hx hy` | Доказательство `x * y ∈ S` |
| Дано `hx` | `S.inv_mem hx` | Доказательство `x⁻¹ ∈ S` |
| Принадлежность образу | `Subgroup.mem_map` | `z ∈ S.map f ↔ ∃ x ∈ S, f x = z`; выбирается элемент источника и два подтверждения |
| Принадлежность прообразу | `Subgroup.mem_comap` | `x ∈ U.comap f ↔ f x ∈ U`; `x` уже фиксирован |
| Принадлежность ядру | `MonoidHom.mem_ker` | `x ∈ f.ker ↔ f x = 1`; `f` и `x` — неявные параметры |
| Принадлежность образу всей группы | `MonoidHom.mem_range` | `z ∈ f.range ↔ ∃ x, f x = z`; ограничения `x ∈ S` уже нет |
| Верхняя грань двух подгрупп | `Subgroup.sup_eq_closure S T` | `S ⊔ T` равно подгруппе, порождённой объединением носителей |

`S` в позиции типа обозначает подтип элементов с доказательством принадлежности. В частности, `Nat.card S` считает элементы подгруппы, а `S ≤ T` выражает включение подгрупп.

## Конечность, действия и факторгруппы

Для действий дано `[MulAction G X]`, `g h : G`, `x : X`. Для факторов `N : Subgroup G` и `[N.Normal]`; нормальность нужна для групповой структуры `G ⧸ N`. `Nat.card` возвращает `0` на бесконечных типах.

| Данные и математический смысл | Имя или вызов | Результат и существенное условие |
|---|---|---|
| Формула Лагранжа $[G:S]\,\lvert S\rvert=\lvert G\rvert$ | `S.index_mul_card` | `S.index * Nat.card S = Nat.card G`; сама лемма не требует `[Finite G]` |
| `[Finite G]`, `p n : ℕ`, `[Fact p.Prime]`, `hdvd : p^n ∣ Nat.card G` | `Sylow.exists_subgroup_card_pow_prime p hdvd` | Существование подгруппы порядка `p^n` |
| Закон действия произведения | `mul_smul g h x` | `(g * h) • x = g • (h • x)` |
| Назначение образов букв `u : A → G` | `FreeGroup.lift u` | Гомоморфизм `FreeGroup A →* G`; `lift` само является эквивалентностью назначений и гомоморфизмов |
| `rels : Set (FreeGroup A)`, доказано `hrel : ∀ r ∈ rels, (FreeGroup.lift u) r = 1` | `PresentedGroup.toGroup hrel` | `PresentedGroup rels →* G`; отношения проверяются до построения |
| Выбрана точка `x : X` | `MulAction.orbitEquivQuotientStabilizer G x` | Биекция орбиты с типом смежных классов стабилизатора; нормальность не требуется |
| Действие группы на себе левыми сдвигами | `Equiv.Perm.subgroupOfMulAction G G` | `G ≃* (MulAction.toPermHom G G).range`; целью является образ |
| Нормальная `N` | `QuotientGroup.mk' N` | Проекция `G →* G ⧸ N` |
| `f : G →* H`, `hN : N ≤ f.ker` | `QuotientGroup.lift N f hN` | Гомоморфизм `G ⧸ N →* H`, корректный на классах |
| Произвольный `f : G →* H` | `QuotientGroup.quotientKerEquivRange f` | `G ⧸ f.ker ≃* f.range`; нормальность ядра автоматическая |
| Инъективность гомоморфизма | `MonoidHom.ker_eq_bot_iff f` | `f.ker = ⊥ ↔ Function.Injective f` |
| `f : G →* H`, `g : G →* K` | `MonoidHom.ker_prod f g` | `(f.prod g).ker = f.ker ⊓ g.ker` |

## Кольца, идеалы и КТО

Здесь `[CommRing R] [CommRing S]`, `f : R →+* S`, `I J : Ideal R`. В некоммутативных версиях части лемм отдельно требуют `[I.IsTwoSided]`; в коммутативном кольце двусторонность автоматическая. Подкольцо содержит `1`, а произвольный идеал не обязан его содержать.

| Данные и математический смысл | Имя или вызов | Результат |
|---|---|---|
| Мультипликативная часть кольцевого гомоморфизма | `Units.map f.toMonoidHom` | Гомоморфизм `Rˣ →* Sˣ`; `Units.map` принимает именно гомоморфизм моноидов |
| `u : Rˣ` | `Units.mul_inv u` | `(u : R) * ↑(u⁻¹) = 1` в кольце `R` |
| Класс элемента равен нулю | `Ideal.Quotient.eq_zero_iff_mem` | `Ideal.Quotient.mk I x = 0 ↔ x ∈ I`; `.mpr hx` использует `hx : x ∈ I` |
| `hI : I ≤ RingHom.ker f` | `Ideal.Quotient.lift I f hI` | `R ⧸ I →+* S`; `hI` раскрывается в `∀ x ∈ I, f x = 0` |
| Фактор по ядру и образ | `RingHom.quotientKerEquivRange f` | `R ⧸ RingHom.ker f ≃+* f.range`; конструкция изоморфизма |
| Произведение и пересечение идеалов | `Ideal.mul_le_inf` | Доказательство `I * J ≤ I ⊓ J` |
| Взаимная простота | `Ideal.isCoprime_iff_sup_eq` | `IsCoprime I J ↔ I ⊔ J = ⊤`; справа сумма идеалов равна всему кольцу |
| Семейство `A : ι → Ideal R` | `Ideal.ker_Pi_Quotient_mk A` | Ядро `RingHom.pi (fun i => Ideal.Quotient.mk (A i))` равно `⨅ i, A i` |
| Допустимость спуска `hI : ∀ x ∈ I, f x = 0` | `Ideal.injective_lift_iff hI` | Инъективность построенного спуска равносильна `RingHom.ker f = I` |
| `[Finite ι]`, `A : ι → Ideal R`, `h : ∀ i j, i ≠ j → IsCoprime (A i) (A j)` | `Ideal.quotientInfRingEquivPiQuotient A h` | `(R ⧸ ⨅ i, A i) ≃+* (Π i, R ⧸ A i)`; `[Fintype ι]` также достаточно |
| `[Fintype ι]`, `a : ι → ℕ`, `h : ∀ i j, i ≠ j → Nat.Coprime (a i) (a j)` | `ZMod.prodEquivPi a h` | `ZMod (∏ i, a i) ≃+* (Π i, ZMod (a i))` |

## Многочлены и перенос коэффициентов

`R[X]` — `Polynomial R`; `p,q : R[X]`, `r : R`. Полиномиальные формулы ниже говорят о формальных многочленах. При подстановке тип значения определяется точкой и способом переноса коэффициентов.

| Данные и математический смысл | Имя или вызов | Результат и условия |
|---|---|---|
| `[Semiring R] [NoZeroDivisors R]` | `Polynomial.degree_mul` | `(p * q).degree = p.degree + q.degree`; допускается `degree 0 = ⊥` |
| Те же структуры, `hp : p ≠ 0`, `hq : q ≠ 0` | `Polynomial.natDegree_mul hp hq` | `(p * q).natDegree = p.natDegree + q.natDegree` |
| Полукольцо без делителей нуля | `Polynomial.natDegree_comp` | `(p.comp q).natDegree = p.natDegree * q.natDegree` |
| `[CommRing R] [IsDomain R]`, `r : R` | `Polynomial.roots_X_sub_C r` | `(Polynomial.X - Polynomial.C r).roots = {r}` как мультимножество |
| Утверждение, что `r` — корень | `Polynomial.IsRoot p r` | По определению `p.eval r = 0`; это свойство, а не доказательство |
| `f : R →+* S`, `x : S` | `Polynomial.eval₂ f x p` | Значение в `S`, коэффициенты перенесены через `f` |
| `[CommSemiring R] [Semiring A] [Algebra R A]`, `a : A` | `Polynomial.aeval_X a` | Подстановка `a` в `X` даёт `a`; источник коэффициентов — `R` |
| `[CommRing R] [CommRing A] [IsDomain A] [Algebra R A]` | `Polynomial.aroots p A` | Мультимножество корней после переноса коэффициентов в `A` |
| `[CommSemiring R]`, назначение `v : ι → R` | `MvPolynomial.eval v` | Гомоморфизм `MvPolynomial ι R →+* R` |

Перед переходом к операторам проверь, в какой алгебре выполняется `aeval`. Для факторов сравни типы `QuotientGroup.lift`, `Ideal.Quotient.lift` и `Submodule.liftQ`: во всех случаях есть условие независимости от представителя, но нулевой элемент и сохраняемые операции различаются.
