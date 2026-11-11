# Hierarchies: интерфейсы и законы

Проверяемый контекст: Lean 4.34.0, `import Mathlib`. Собственные имена `ToyMonoid`, `MiniOrder`, `ToyHom`, `ClosedMul`, `Balanced`, `quotientMul` локальны урокам. Сначала назови нужные типы и экземпляры, затем выбирай инструмент.

## Алгебра и скаляры

| Математическое утверждение | Точное имя | Достаточный контекст курса | Применение |
|---|---|---|---|
| $ab=ac\Rightarrow b=c$ | `mul_left_cancel` | `[Group G]`; библиотеке достаточно более слабой левой сокращаемости | `exact mul_left_cancel h` |
| $a+b=a+c\Rightarrow b=c$ | `add_left_cancel` | `[AddGroup A]` | `exact add_left_cancel h` |
| $b+a=c+a\Rightarrow b=c$ | `add_right_cancel` | `[AddGroup A]` | `exact add_right_cancel h` |
| $(a+b)c=ac+bc$ | `add_mul` | `[Ring R]`; достаточно и соответствующего полукольцевого интерфейса | `exact add_mul a b c` |
| $c(a+b)=ca+cb$ | `mul_add` | `[Ring R]` | `rw [mul_add]` |
| $a\le b\Rightarrow ca\le cb$ в $\mathbb N$ | `Nat.mul_le_mul_left` | `a b c : ℕ`, `h : a≤b` | `exact Nat.mul_le_mul_left c h` |
| $r\bullet(x+y)=r\bullet x+r\bullet y$ | `smul_add` | `[Ring R] [AddCommGroup M] [Module R M]` | `rw [smul_add]` |
| $(r+s)\bullet x=r\bullet x+s\bullet x$ | `add_smul` | Те же условия | `rw [add_smul]` |
| $(rs)\bullet x=r\bullet(s\bullet x)$ | `mul_smul` | Те же условия; скаляры $r,s:R$ | `rw [mul_smul]` |
| $n\bullet a=(n:\mathbb Z)a$ в $\mathbb Z$ | `nsmul_eq_mul` | `n : ℕ`, `a : ℤ` | `exact nsmul_eq_mul n a` |
| $z\bullet a=za$ в $\mathbb Z$ | `zsmul_eq_mul` | `z a : ℤ` | `exact zsmul_eq_mul a z` |

Условия таблицы намеренно фиксируют достаточный контекст уроков. Не все они минимальны: `smul_add`, например, существует для более слабых действий, чем Module. С другой стороны, одну лишь операцию `SMul R M` нельзя считать доказательством закона `smul_add`.

## Наследование и вычисления

| Цель | Конструкция | Что проверить |
|---|---|---|
| Создать класс и родительскую проекцию | `class C ... extends B ... where` | Совпадают ли общие поля и видны ли все параметры в цели поиска |
| Найти экземпляр | `#synth C α` | Сначала должен быть известен `α` |
| Посмотреть фактические поля конструктора | `#check C.mk` | `extends` может объединить совпадающие поля родителей |
| Зарегистрировать конкретную модель | `instance : C α where ...` | Существующие экземпляры на этом типе не должны задавать несовместимые данные |
| Создать запись, не регистрируя её | `def model : C α := ...` | Можно передать явно или локально установить через `letI := model` |
| Перевести мультипликативную теорему | `@[to_additive target_name]` | Имена `target_name` и исходной теоремы должны быть различны |
| Вычислительное равенство | `rfl` | Раскрытия определений действительно приводят к одним термам |

`repeat_integer_formula` показывает равенство по доказательству, пример `integerRepeat.times` — равенство по вычислению. Это разные требования.

## Морфизмы

В следующих строках `f : F`, `[FunLike F M N]`, `[Monoid M]`, `[Monoid N]`, `[MonoidHomClass F M N]`. Это обобщённый интерфейс. При `f : M →* N`, `ToyHom M N` или `R →+* S` необходимые экземпляры обычно находятся автоматически.

| Утверждение | Точное имя | Дополнительные условия | Применение |
|---|---|---|---|
| $f(1)=1$ | `map_one` | Нет | `exact map_one f` |
| $f(xy)=f(x)f(y)$ | `map_mul` | `x y : M` | `exact map_mul f x y` |
| $f(x^{-1})=f(x)^{-1}$ | `map_inv` | В 95 `[Group M] [Group N]` | `exact map_inv f x` |
| $\forall x,f(x)=g(x)\Rightarrow f=g$ | `DFunLike.ext` | `f g : F`, соответствующий DFunLike/FunLike | `exact DFunLike.ext f g h` |
| Монотонное отображение сохраняет ≤ | `OrderHom.monotone` | `f : α →o β`, `[Preorder α] [Preorder β]`, `h : x≤y` | `exact f.monotone h` |

`outParam` направляет поиск типов, но не добавляет математического закона. `FunLike` даёт применение и экстенсиональность, но само по себе не даёт `map_mul`.

## Подобъекты

| Утверждение / действие | Точное имя | Контекст | Применение |
|---|---|---|---|
| Равенство подобъектов по принадлежности | `SetLike.ext` | `S T : Submonoid M` или `Subgroup G` | `apply SetLike.ext; intro x; ...` |
| Равенство элементов подтипа | `Subtype.ext` | `x y : S`; достаточно равенства в носителе | `apply Subtype.ext; ...` |
| Единица принадлежит подмоноиду | `Submonoid.one_mem` | `S : Submonoid M`, `[Monoid M]` | `exact S.one_mem` |
| Замкнутость по произведению | `Submonoid.mul_mem` / `Subgroup.mul_mem` | `hx : x∈S`, `hy : y∈S` | `exact S.mul_mem hx hy` |
| Замкнутость по обратному | `Subgroup.inv_mem` | `S : Subgroup G`, `[Group G]`, `hx : x∈S` | `exact S.inv_mem hx` |
| $x\in S\sqcap T\leftrightarrow x\in S\land x\in T$ | `Submonoid.mem_inf` | Подмоноиды одного моноида | `exact Submonoid.mem_inf` |
| $S\le S\sqcup T$ | `le_sup_left` | Решётка подобъектов | `have hx' : x ∈ S ⊔ T := (show S ≤ S ⊔ T from le_sup_left) hx` |
| $T\le S\sqcup T$ | `le_sup_right` | Аналогично | `have hy' : y ∈ S ⊔ T := (show T ≤ S ⊔ T from le_sup_right) hy` |
| $S\sqcap T\le S$ | `inf_le_left` | Решётка подобъектов | `exact inf_le_left` |

Включение `S ≤ T` действует как функция: передаёшь доказательство `x∈S`, получаешь `x∈T`. Это не приведение элементов `x : S` в `T`; для нового элемента подтипа нужно снова собрать значение с доказательством.

## Фактор

Здесь `S : Setoid M`, `x y : M`; `S.r x y` — отношение.

| Математический смысл | Точное имя | Условие | Применение |
|---|---|---|---|
| Создать класс представителя | `Quotient.mk` | Заданный Setoid | `Quotient.mk S x` |
| Связанные представители дают один класс | `Quotient.sound` | `h : S.r x y` | `exact Quotient.sound h` |
| Равные классы имеют связанные представители | `Quotient.exact` | `h : Quotient.mk S x = Quotient.mk S y` | `exact Quotient.exact h` |
| Перенести функцию с постоянством на классах | `Quotient.lift` | `f : M→β`, `h : ∀ a b, S.r a b → f a=f b` | `Quotient.lift f h` |
| Перенести бинарную операцию | `Quotient.map₂` | Совместимость по двум представителям | `Quotient.map₂ (· * ·) (fun {_ _} ha {_ _} hb => h _ _ _ _ ha hb)` |
| Доказать свойство одного класса | `Quotient.inductionOn` | Цель — пропозиция о классе | `induction q using Quotient.inductionOn with ...` |
| Доказать ассоциативность на классах | `Quotient.inductionOn₃` | Три класса и соответствующая пропозиция | `induction x,y,z using Quotient.inductionOn₃ with ...` |

В уроке закон `h` имеет явные аргументы `a a' b b'`, затем два доказательства. Сам `Quotient.map₂` ожидает `{a a'}`, первое доказательство, `{b b'}`, второе доказательство. Лямбда в таблице переводит один порядок в другой. Если Lean не видит нужный Setoid, явно укажи `S` или тип выражения.
