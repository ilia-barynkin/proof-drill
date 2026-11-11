# Теория чисел: утверждение → лемма → применение

Контекст: `import Mathlib`, `open BigOperators Finset`; натуральные числа, если не указано иначе. Короткие вызовы предполагают параметры из столбца «условия». Имена проверяются на mathlib v4.34.0.

## Простые, делимость, взаимная простота

| Математическое утверждение | Имя | Условия и вызов |
|---|---|---|
| $p\mid ab\leftrightarrow p\mid a\lor p\mid b$ | `Nat.Prime.dvd_mul` | `hp : p.Prime`; `hp.dvd_mul.mp h` разбирает делимость, `.mpr` собирает |
| $p\mid m^k\Rightarrow p\mid m$ | `Nat.Prime.dvd_of_dvd_pow` | `hp.dvd_of_dvd_pow h`; простота существенна |
| $p\mid m, p\mid n\Rightarrow p\mid\gcd(m,n)$ | `Nat.dvd_gcd` | `Nat.dvd_gcd hm hn` |
| $\gcd(m,n)=1$ | `Nat.Coprime.gcd_eq_one` | `hc : m.Coprime n`; `hc.gcd_eq_one` |
| $p\ge2$ | `Nat.Prime.two_le` | `hp.two_le` |
| $0<p$ | `Nat.Prime.pos` | `hp.pos` |
| $0<i\le n\Rightarrow i\mid n!$ | `Nat.dvd_factorial` | `Nat.dvd_factorial hi hin`; оба условия существенны |
| $d\mid a,d\mid b\Rightarrow d\mid a-b$ | `Nat.dvd_sub` | `Nat.dvd_sub ha hb`; вычитание в ℕ усечённое |
| $d\mid n,0<n\Rightarrow d\le n$ | `Nat.le_of_dvd` | `Nat.le_of_dvd hn hd` |
| $d\mid n\Rightarrow n/d\mid n$ | `Nat.div_dvd_of_dvd` | `Nat.div_dvd_of_dvd hd` |

## Факторизация

| Утверждение | Имя | Условия и вызов |
|---|---|---|
| $v_p(ab)=v_p(a)+v_p(b)$ | `Nat.factorization_mul` | `ha:a≠0`, `hb:b≠0`; `rw [Nat.factorization_mul ha hb]`; затем `rfl` для точки |
| $v_p(n^k)=k v_p(n)$ | `Nat.factorization_pow` | `rw [Nat.factorization_pow]`; `rfl` раскрывает точечное действие |
| $v_p(p)=1$ | `Nat.Prime.factorization` | `rw [hp.factorization]; simp` |
| Список простых множителей даёт исходное ненулевое число | `Nat.prod_primeFactorsList` | `hn:n≠0`; `Nat.prod_primeFactorsList hn : n.primeFactorsList.prod = n` |
| Единственность списка простых с кратностями | `Nat.primeFactorsList_unique` | `hprod:l.prod=n`, `hp:∀ p∈l, p.Prime`; `Nat.primeFactorsList_unique hprod hp : l.Perm n.primeFactorsList` |

`factorization` определена и для нуля. Условия ненулевости в правиле произведения — условие корректности именно этого библиотечного определения, а не требование добавлять взаимную простоту. Для более общих структур существует `multiplicity`.

## Индукция, суммы, конечные границы

| Утверждение | Имя | Вызов |
|---|---|---|
| Индукция по всем меньшим натуральным | `Nat.strong_induction_on` | `induction n using Nat.strong_induction_on with ...`; гипотеза принимает `m<n` |
| Сумма до $n+1$ = сумма до $n$ + член $n$ | `Finset.sum_range_succ` | `rw [Finset.sum_range_succ]` |
| Произведение до $n+1$ | `Finset.prod_range_succ` | `rw [Finset.prod_range_succ]` |
| Положительность факториала | `Nat.factorial_pos` | `Nat.factorial_pos n` |
| Элемент делит произведение натуральных | `Finset.dvd_prod_of_mem` | `Finset.dvd_prod_of_mem _ hx` |
| Значение не превосходит конечный sup | `Finset.le_sup` | `have : x ≤ s.sup id := Finset.le_sup (f := id) hx` |
| Принадлежность удалению | `Finset.mem_erase` | `simp only [Finset.mem_erase] at h`: `x≠a ∧ x∈s` |

## Фибоначчи: местные имена и усиление

В `DrillLean.NumberTheory.Lesson78`:

| Объект | Утверждение или назначение | Применение |
|---|---|---|
| `fib_add_two` | $F_{n+2}=F_n+F_{n+1}$ | `rw [fib_add_two]` |
| `fib_add` | $F_{m+n+1}=F_mF_n+F_{m+1}F_{n+1}$ | `have h := fib_add m n` |
| `fib_eq` | Формула Бине в ℝ | Подготовленное чтение, преобразование типов встроено в формулировку |
| `fast.aux` | Осталось шагов + два аккумулятора | Раскрыть `rw [fast.aux]` |
| `Nat.coprime_add_self_right` | Удаление слагаемого из gcd | `simp only [Nat.coprime_add_self_right]` |

`induction n generalizing m` делает индуктивную гипотезу универсальной по `m`. Ни `simp`, ни перестановка аргументов после начала индукции сами не усиливают уже зафиксированную гипотезу.
