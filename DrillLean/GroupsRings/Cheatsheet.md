# Группы и кольца: точные имена

Контекст таблиц: произвольные типы `G H`, экземпляры `[Group G] [Group H]`; для кольцевых строк `[CommRing R] [CommRing S]`; `f` имеет указанный упакованный тип. Указаны достаточные условия курса: библиотечная лемма иногда работает для более слабой структуры. Читай фактический тип через `#check`, особенно неявные аргументы. Приём с `.mp` использует утверждение слева направо, `.mpr` — справа налево.

## Гомоморфизмы и подгруппы

| Математическое утверждение | Точное имя | Условия и короткое применение |
|---|---|---|
| $f(xy)=f(x)f(y)$ | `MonoidHom.map_mul` | `f : G →* H`; `f.map_mul x y`; достаточно моноидов |
| $f(x^{-1})=f(x)^{-1}$ | `MonoidHom.map_inv` | Группы; `f.map_inv x` |
| Биективный гомоморфизм — изоморфизм | `MulEquiv.ofBijective` | `h : Function.Bijective f`; `MulEquiv.ofBijective f h`; noncomputable |
| $xy\in S$ из $x,y\in S$ | `Subgroup.mul_mem` | `S.mul_mem hx hy` |
| $x^{-1}\in S$ из $x\in S$ | `Subgroup.inv_mem` | `S.inv_mem hx` |
| Образ имеет свидетеля | `Subgroup.mem_map` | `y ∈ S.map f ↔ ∃ x, x ∈ S ∧ f x = y`; `⟨x,hx,rfl⟩` |
| Прообраз проверяет значение | `Subgroup.mem_comap` | `x ∈ T.comap f ↔ f x ∈ T`; часто достаточно `change f x ∈ T` |
| Ядро — прообраз единицы | `MonoidHom.mem_ker` | `f.mem_ker` имеет цель `x ∈ f.ker ↔ f x = 1` |
| Образ всей группы | `MonoidHom.mem_range` | `f.mem_range`; свидетель — элемент источника |
| Верхняя грань порождена объединением | `Subgroup.sup_eq_closure` | `rw [Subgroup.sup_eq_closure]` |

## Конечность, действия, факторы

| Утверждение | Точное имя | Условия и применение |
|---|---|---|
| $[G:S]|S|=|G|$ | `Subgroup.index_mul_card` | `S.index_mul_card`; для численного смысла конечности помни поведение `Nat.card` |
| Подгруппа порядка $p^n$ | `Sylow.exists_subgroup_card_pow_prime` | `[Finite G] [Fact p.Prime]`, `h : p^n ∣ Nat.card G`; `... p h` |
| $(gh)\cdot x=g\cdot(h\cdot x)$ | `mul_smul` | `[MulAction G X]`; `mul_smul g h x` |
| Продолжение образов букв | `FreeGroup.lift` | `f : S → G`; `FreeGroup.lift f : FreeGroup S →* G` |
| Спуск из заданной группы | `PresentedGroup.toGroup` | Требуется доказательство, что все слова-отношения переходят в 1 |
| Орбита — смежные классы по стабилизатору | `MulAction.orbitEquivQuotientStabilizer` | `... G x`; нормальность не нужна; эквивалентность типов |
| Представление Кэли | `Equiv.Perm.subgroupOfMulAction` | `... G G : G ≃* (MulAction.toPermHom G G).range` |
| Проекция в фактор | `QuotientGroup.mk'` | `N : Subgroup G`, `[N.Normal]`; `QuotientGroup.mk' N` |
| Спуск гомоморфизма | `QuotientGroup.lift` | `h : N ≤ f.ker`; `QuotientGroup.lift N f h` |
| Первая теорема об изоморфизме | `QuotientGroup.quotientKerEquivRange` | `... f : G ⧸ f.ker ≃* f.range` |
| Инъективность через ядро | `MonoidHom.ker_eq_bot_iff` | `f.ker = ⊥ ↔ Function.Injective f`; направление важно |
| Ядро пары карт | `MonoidHom.ker_prod` | Ядро `f.prod g` — пересечение ядер |

## Кольца, идеалы, КТО

| Утверждение | Точное имя | Условия и применение |
|---|---|---|
| Единицы переходят в единицы | `Units.map` | `f : R →+* S`; `Units.map f : Rˣ →* Sˣ` |
| $u u^{-1}=1$ после приведения к кольцу | `Units.mul_inv` | `u : Rˣ`; `Units.mul_inv u` |
| $[x]=0\iff x\in I$ | `Ideal.Quotient.eq_zero_iff_mem` | `Ideal.Quotient.eq_zero_iff_mem.mpr hx` |
| Спуск кольцевого гомоморфизма | `Ideal.Quotient.lift` | `h : I ≤ RingHom.ker f`; `Ideal.Quotient.lift I f h` |
| $R/\ker f\cong\operatorname{range}f$ | `RingHom.quotientKerEquivRange` | `RingHom.quotientKerEquivRange f`; noncomputable |
| $IJ\subseteq I\cap J$ | `Ideal.mul_le_inf` | Произвольные идеалы коммутативного кольца |
| $I+J=R$ | `Ideal.isCoprime_iff_sup_eq` | `Ideal.isCoprime_iff_sup_eq.mp h` из `IsCoprime I J` |
| Ядро семейства проекций — пересечение | `Ideal.ker_Pi_Quotient_mk` | Используется для `RingHom.pi fun i => Ideal.Quotient.mk (I i)` |
| Инъективность спуска | `Ideal.injective_lift_iff` | Разворачивает инъективность построенного `Ideal.Quotient.lift` в равенство ядра |
| КТО для идеалов | `Ideal.quotientInfRingEquivPiQuotient` | `[Fintype ι]`; `h : ∀ i j, i ≠ j → IsCoprime (I i) (I j)`; `... I h` |
| КТО для натуральных модулей | `ZMod.prodEquivPi` | `[Fintype ι]`, попарная `Nat.Coprime`; `ZMod.prodEquivPi a h` |

## Многочлены

| Утверждение | Точное имя | Условия и применение |
|---|---|---|
| $\deg(pq)=\deg p+\deg q$ | `Polynomial.degree_mul` | `[Semiring R] [NoZeroDivisors R]`; версия `degree`, допускает нулевые множители |
| $\operatorname{natDegree}(pq)=\operatorname{natDegree}p+\operatorname{natDegree}q$ | `Polynomial.natDegree_mul` | Те же структуры, дополнительно `hp : p ≠ 0`, `hq : q ≠ 0`; `... hp hq` |
| Степень композиции | `Polynomial.natDegree_comp` | Полукольцо без делителей нуля; степень композиции — произведение степеней |
| Корни $X-r$ | `Polynomial.roots_X_sub_C` | В курсе `[CommRing R] [IsDomain R]`; `... r` |
| Корень означает нулевую подстановку | `Polynomial.IsRoot` | `Polynomial.IsRoot p r` разворачивается в `p.eval r = 0` |
| Подстановка в алгебру | `Polynomial.aeval_X` | `aeval a X = a`; структура `Algebra R A` |
| Несколько переменных | `MvPolynomial.eval` | Подстановка семейства значений `ι → R`, например `![0,1]` |

Для дальнейшего перехода к операторам повтори условия `aeval`, а для линейных факторов — сравни `QuotientGroup.lift`, `Ideal.Quotient.lift` и `Submodule.liftQ`.
