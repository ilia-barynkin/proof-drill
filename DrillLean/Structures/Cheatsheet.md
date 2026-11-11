# Structures: точные инструменты

Контекст: Lean 4.34.0, `import Mathlib`, `set_option autoImplicit false`. Имена собственных структур доступны внутри namespace соответствующего урока. Таблица — средство проверки памяти: сначала сформулируй утверждение с условиями, затем открывай строку.

## Данные и равенства

| Математический смысл | Точное имя / конструкция | Контекст и условия | Короткое применение |
|---|---|---|---|
| Равенство точек по координатам | `Point.ext` (86) | `p q : Point`, `hx : p.x=q.x`, `hy : p.y=q.y` | `exact Point.ext hx hy` |
| Равенство элементов подтипа по значениям | `Subtype.ext` | `x y : {a : α // P a}`, равенство `x.val=y.val` | `apply Subtype.ext; ...` |
| Применить функцию, обратную к биекции | `Equiv.symm_apply_apply` | `f : α ≃ β`, `x : α` | `exact f.symm_apply_apply x` |
| Применить биекцию после её обратной | `Equiv.apply_symm_apply` | `f : α ≃ β`, `y : β` | `exact f.apply_symm_apply y` |
| Сократить справа элемент и обратный | `mul_inv_cancel_right` | `[Group G]`, `a b : G`; коммутативность не нужна | `exact mul_inv_cancel_right a b` |

`Point.ext` — имя, автоматически сгенерированное для конкретной структуры, а не универсальная лемма о любых типах. `Subtype.ext` не требует сравнивать доказательства `x.property` и `y.property`.

## Симплекс и суммы

| Утверждение | Точное имя | Контекст | Применение |
|---|---|---|---|
| $\sum_i(f_i+g_i)=\sum_i f_i+\sum_i g_i$ | `Finset.sum_add_distrib` | Конечная сумма, аддитивный коммутативный моноид значений; в 87 — `ℝ` | `rw [Finset.sum_add_distrib]` |
| $c\sum_i f_i=\sum_i cf_i$ | `Finset.mul_sum` | Конечная сумма и распределительность; в 87 — `ℝ` | `rw [← Finset.mul_sum]` выносит $c$ |
| $\sum_i f_i\,c=(\sum_i f_i)c$ | `Finset.sum_mul` | Аналогично предыдущей строке | `rw [← Finset.sum_mul]` выносит правый множитель |
| Неотрицательное произведение | `mul_nonneg` | `ha : 0≤a`, `hb : 0≤b`; в уроке вещественные числа | `exact mul_nonneg ha hb` |
| $0<a\Rightarrow0<a^2$ | `sq_pos_of_pos` | В 87 `a : ℝ`; более общий тип должен поддерживать соответствующий упорядоченный кольцевой интерфейс | `exact sq_pos_of_pos ha` |

Последние строки намеренно фиксируют используемый в уроке числовой тип. Это достаточные библиотечные условия, а не утверждение об их математической минимальности. Для произвольной структуры уточняй тип через `#check`.

## Целочисленное деление

Здесь `a b : ℤ`, `hb : 0 < b`. Символы `/` и `%` означают целочисленные операции.

| Утверждение | Имя | Условия / направление | Короткое применение |
|---|---|---|---|
| $b(a/b)+a\%b=a$ | `Int.mul_ediv_add_emod` | Положительность и ненулевость не нужны | `have h := Int.mul_ediv_add_emod a b` |
| $0\le a\%b$ | `Int.emod_nonneg` | Нужен `b ≠ 0` | `have h := Int.emod_nonneg a hb.ne'` |
| $a\%b<b$ | `Int.emod_lt_of_pos` | Нужен `0 < b` | `have h := Int.emod_lt_of_pos a hb` |
| $\lvert r\rvert\le c\leftrightarrow-c\le r\land r\le c$ | `abs_le` | Для `r c : ℤ`; знак $c$ заранее не нужен для эквивалентности | `rw [abs_le]` |
| Натуральный модуль неотрицательного целого возвращает то же целое | `Int.natAbs_of_nonneg` | `h : 0≤a` | `exact Int.natAbs_of_nonneg h` |

У `hb.ne'` направление `b ≠ 0`; у `hb.ne` направление `0 ≠ b`. Обращай внимание на ориентацию при передаче аргумента.

## Гауссова норма и евклидова структура

Здесь `x y p a b : GaussianInt`. Учебный `GI` из 89 — отдельный тип; для него эти библиотечные имена неприменимы.

| Утверждение | Точное имя | Условия | Применение |
|---|---|---|---|
| $N(xy)=N(x)N(y)$ | `Zsqrtd.norm_mul` | Доступно для `GaussianInt`, являющегося `Zsqrtd (-1)` | `exact Zsqrtd.norm_mul x y` |
| $0\le N(x)$ | `GaussianInt.norm_nonneg` | Без условий на $x$ | `exact GaussianInt.norm_nonneg x` |
| $N(x)=0\leftrightarrow x=0$ | `GaussianInt.norm_eq_zero` | Без условий | `exact GaussianInt.norm_eq_zero` |
| $0<N(x)\leftrightarrow x\ne0$ | `GaussianInt.norm_pos` | Без условий; направление существенно | `exact GaussianInt.norm_pos.mpr hx` |
| $(N(x).\mathrm{natAbs}:\mathbb Z)=N(x)$ | `GaussianInt.abs_natCast_norm` | Без условий | `exact GaussianInt.abs_natCast_norm x` |
| $x\%y=x-y(x/y)$ | `GaussianInt.mod_def` | Включая $y=0$ | `rw [GaussianInt.mod_def]` |
| $N(x\%y)<N(y)$ | `GaussianInt.norm_mod_lt` | `hy : y ≠ 0`; $y$ неявный | `exact GaussianInt.norm_mod_lt x hy` |
| Та же оценка для натуральной меры | `GaussianInt.natAbs_norm_mod_lt` | `hy : y ≠ 0` | `exact GaussianInt.natAbs_norm_mod_lt x hy` |
| $(N(x)).\mathrm{natAbs}\le(N(xy)).\mathrm{natAbs}$ | `GaussianInt.norm_le_norm_mul_left` | `hy : y ≠ 0` | `exact GaussianInt.norm_le_norm_mul_left x hy` |
| Неразложимость равносильна простоте | `irreducible_iff_prime` | Для `GaussianInt` нужные экземпляры получены из EuclideanDomain | `have hp' : Prime p := irreducible_iff_prime.mp hp` |
| Простой делитель произведения делит множитель | `Prime.dvd_or_dvd` | `hp' : Prime p`, `h : p ∣ a*b` | `exact hp'.dvd_or_dvd h` |

У `irreducible_iff_prime` евклидовость — достаточный контекст этого урока, не минимальное математическое условие: результат работает в более широких факториальных структурах. Не переносить его в произвольный `CommRing` без проверки предпосылок.
