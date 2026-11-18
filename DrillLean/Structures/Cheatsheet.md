# Structures: данные, условия и инструменты

Контекст: Lean/mathlib проекта, `import Mathlib`, `set_option autoImplicit false`. Собственные `Point`, `Standard`, `GI` находятся в пространствах имён уроков 86, 87 и 89 соответственно. Ниже указаны достаточные условия для задач серии; библиотечные теоремы иногда работают и в более общих структурах.

## Данные и равенство

| Задача | Имя | Данные и тип результата |
|---|---|---|
| Собрать точку | `Point.mk` (86) | При `a b : ℤ` выражение `Point.mk a b : Point` задаёт поля `x=a`, `y=b` |
| Равенство точек по полям | `Point.ext` (86) | При `p q : Point`, `hx : p.x = q.x`, `hy : p.y = q.y` терм `Point.ext hx hy` доказывает `p = q` |
| Равенство элементов подтипа | `Subtype.ext` | При `x y : {a : α // P a}` и `h : x.val = y.val` терм `Subtype.ext h` доказывает `x = y` |
| Обратная функция после прямой | `Equiv.symm_apply_apply` | `f : α ≃ β`, `x : α`; `f.symm_apply_apply x : f.symm (f x) = x` |
| Прямая функция после обратной | `Equiv.apply_symm_apply` | `f : α ≃ β`, `y : β`; `f.apply_symm_apply y : f (f.symm y) = y` |
| Сократить элемент и обратный | `mul_inv_cancel_right` | `[Group G]`, `a b : G`; `mul_inv_cancel_right a b : a*b*b⁻¹ = a`. Коммутативность не нужна |

`Point.ext` относится к конкретной структуре Point. `Subtype.ext` относится к значениям с доказанным условием; сравнивать `x.property` и `y.property` отдельно не требуется. `rfl` подходит, когда обе стороны совпадают после вычисления определений; совпадение математического смысла само по себе недостаточно.

## Симплекс и конечные суммы

Для `p : Standard n` поле `p.weight : Fin n → ℝ` содержит веса, `p.nonneg i` доказывает их неотрицательность, `p.total` — сумму 1. В таблице `s : Finset ι`, `f g : ι → ℝ`, `c : ℝ`.

| Формула | Имя | Применение и направление |
|---|---|---|
| $\sum_{i\in s}(f_i+g_i)=\sum_{i\in s}f_i+\sum_{i\in s}g_i$ | `Finset.sum_add_distrib` | Равенство для двух функций на одном наборе; `rw [Finset.sum_add_distrib]` разделяет сумму |
| $c\sum_{i\in s}f_i=\sum_{i\in s}cf_i$ | `Finset.mul_sum` | `Finset.mul_sum s f c`; обратное переписывание выносит левый множитель |
| $(\sum_{i\in s}f_i)c=\sum_{i\in s}f_i c$ | `Finset.sum_mul` | `Finset.sum_mul s f c`; обратное переписывание выносит правый множитель |
| $0\le ab$ | `mul_nonneg` | При `ha : 0 ≤ a`, `hb : 0 ≤ b` терм `mul_nonneg ha hb` относится к `a b : ℝ` |
| $0<a^2$ | `sq_pos_of_pos` | При `a : ℝ`, `ha : 0 < a` терм `sq_pos_of_pos ha` доказывает положительность квадрата |

Для `sum_add_distrib` достаточно аддитивного коммутативного моноида значений, а для распределения множителя нужен соответствующий полукольцевой интерфейс. Контекст `ℝ` предоставляет всё это. Поле `total` и поле `nonneg` структуры остаются отдельными обязанностями при построении нового объекта.

## Целочисленное деление и модуль

Здесь `a b r c : ℤ`. Условия на знак делителя указаны в каждой строке отдельно; `/` и `%` возвращают целые числа.

| Утверждение | Имя | Условия и результат |
|---|---|---|
| $b(a/b)+a\bmod b=a$ | `Int.mul_ediv_add_emod` | `Int.mul_ediv_add_emod a b`; условий на `b` нет |
| $0\le a\bmod b$ | `Int.emod_nonneg` | При `hb : b ≠ 0` вызов `Int.emod_nonneg a hb` |
| $a\bmod b<b$ | `Int.emod_lt_of_pos` | При `hb : 0 < b` вызов `Int.emod_lt_of_pos a hb` |
| $\lvert r\rvert\le c\leftrightarrow -c\le r\land r\le c$ | `abs_le` | Эквивалентность не требует заранее знать знак `c`; её стороны одинаково описывают ограничение |
| $(a.\mathrm{natAbs}:\mathbb Z)=a$ | `Int.natAbs_of_nonneg` | При `ha : 0 ≤ a` терм `Int.natAbs_of_nonneg ha` возвращает равенство после приведения натурального модуля к `ℤ` |

Если `hb : 0 < b`, то `hb.ne' : b ≠ 0`, а `hb.ne : 0 ≠ b`. Порядок сторон важен при передаче в `Int.emod_nonneg`.

## Гауссова норма и евклидово убывание

Здесь `x y p a b : GaussianInt`, а `N(x)` обозначает `x.norm : ℤ`. Это библиотечный тип `Zsqrtd (-1)`, не учебный `GI`; для `GI` используется локальная `energy` и собственные доказательства.

| Утверждение | Имя | Данные и применение |
|---|---|---|
| $N(xy)=N(x)N(y)$ | `Zsqrtd.norm_mul` | `Zsqrtd.norm_mul x y`; общая теорема Zsqrtd применима при параметре `-1` |
| $0\le N(x)$ | `GaussianInt.norm_nonneg` | `GaussianInt.norm_nonneg x`; дополнительных условий нет |
| $N(x)=0\leftrightarrow x=0$ | `GaussianInt.norm_eq_zero` | Эквивалентность для данного `x`; направление выбирается по имеющемуся доказательству |
| $0<N(x)\leftrightarrow x\ne0$ | `GaussianInt.norm_pos` | При `hx : x ≠ 0` терм `GaussianInt.norm_pos.mpr hx` даёт положительность нормы |
| $(N(x).\mathrm{natAbs}:\mathbb Z)=N(x)$ | `GaussianInt.abs_natCast_norm` | `GaussianInt.abs_natCast_norm x`; использует неотрицательность гауссовой нормы |
| $x\bmod y=x-y(x/y)$ | `GaussianInt.mod_def` | `GaussianInt.mod_def x y`; допустимо и при `y=0` |
| $N(x\bmod y)<N(y)$ | `GaussianInt.norm_mod_lt` | При `hy : y ≠ 0` вызов `GaussianInt.norm_mod_lt x hy`; `y` восстанавливается из `hy` |
| Та же оценка в `ℕ` | `GaussianInt.natAbs_norm_mod_lt` | `GaussianInt.natAbs_norm_mod_lt x hy` сравнивает `natAbs` двух норм |
| $N(x).\mathrm{natAbs}\le N(xy).\mathrm{natAbs}$ | `GaussianInt.norm_le_norm_mul_left` | При `hy : y ≠ 0` вызов `GaussianInt.norm_le_norm_mul_left x hy` |
| Неразложимость и простота | `irreducible_iff_prime` | Для GaussianInt: `Irreducible p ↔ Prime p`; `.mp` переводит неразложимость в простоту, `.mpr` — обратно |
| Простой делитель произведения | `Prime.dvd_or_dvd` | При `hp : Prime p`, `h : p ∣ a*b` терм `hp.dvd_or_dvd h` доказывает `p ∣ a ∨ p ∣ b` |

Для эквивалентности неразложимости и простоты евклидова структура является достаточным контекстом серии, но не минимальным условием библиотеки. Произвольного `CommRing` недостаточно. Само имя `Prime` также не следует смешивать с `Nat.Prime`: здесь речь об элементе GaussianInt, а не о натуральном числе.
