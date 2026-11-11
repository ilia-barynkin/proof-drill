# Basics — леммы по математической роли

Контекст всех фрагментов: `import Mathlib`. В таблицах $a,b,c,x,y$ — вещественные числа, если не указан абстрактный тип. Записи вида `h : P` означают уже имеющуюся локальную гипотезу; фрагмент надо вставлять в доказательство подходящей цели.

## Равенства и структуры

| Утверждение | Точное имя | Достаточный контекст | Вызов |
|---|---|---|---|
| $(ab)c=a(bc)$ | `mul_assoc` | `Semigroup R` | `mul_assoc a b c` |
| $ab=ba$ | `mul_comm` | `CommMagma R`; в уроках `CommRing R` | `mul_comm a b` |
| $(a+b)c=ac+bc$ | `add_mul` | В уроках `Ring R` | `add_mul a b c` |
| $a(b+c)=ab+ac$ | `mul_add` | В уроках `Ring R` | `mul_add a b c` |
| $a-b=a+(-b)$ | `sub_eq_add_neg` | В уроках `Ring R` | `rw [sub_eq_add_neg]` |
| $a+b=a+c\Rightarrow b=c$ | `add_left_cancel` | `AddGroup R` достаточно | `add_left_cancel h` |
| $(ab)^{-1}=b^{-1}a^{-1}$ | `mul_inv_rev` | `Group G` достаточно | `mul_inv_rev a b` |

Обозначенный контекст достаточен для приведённого вызова и часто сильнее минимального библиотечного. Коммутативность конкретных $a,b$ математически слабее `CommRing R`. Для обратного произведения коммутативность не нужна, поэтому порядок множителей сохранять обязательно.

## Перенос неравенств

| Утверждение | Точное имя | Условия | Вызов |
|---|---|---|---|
| $a\le b\le c\Rightarrow a\le c$ | `le_trans` | `h₁ : a ≤ b`, `h₂ : b ≤ c` | `le_trans h₁ h₂` |
| $a\le b<c\Rightarrow a<c$ | `lt_of_le_of_lt` | Один строгий второй шаг | `lt_of_le_of_lt h₁ h₂` |
| $a\le b,\ c\le d\Rightarrow a+c\le b+d$ | `add_le_add` | Порядок совместим со сложением | `add_le_add h₁ h₂` |
| $\exp x\le\exp y\iff x\le y$ | `Real.exp_le_exp` | `x y : ℝ`, иных условий нет | `Real.exp_le_exp.mpr h` |
| $\exp x>0$ | `Real.exp_pos` | `x : ℝ` | `Real.exp_pos x` |
| $\log x\le\log y$ | `Real.log_le_log` | `hx : 0 < x`, `hxy : x ≤ y` | `Real.log_le_log hx hxy` |
| $0\le x^2$ | `sq_nonneg` | Здесь `x : ℝ` | `sq_nonneg x` |
| $0\le b-a\iff a\le b$ | `sub_nonneg` | В уроке упорядоченное кольцо | `sub_nonneg.mpr h` / `sub_nonneg.mp h` |
| $ac\le bc$ | `mul_le_mul_of_nonneg_right` | `h : a ≤ b`, `hc : 0 ≤ c` | `mul_le_mul_of_nonneg_right h hc` |

Условие $x>0$ — условие применимости `Real.log_le_log`, а не заявление, что неравенство никогда не выполняется вне положительной полуоси. Условие $c\ge0$ существенно для общего правила умножения оценки.

## Универсальные свойства

| Утверждение | Точное имя | Контекст | Вызов |
|---|---|---|---|
| Из $a\le b$ и $b\le a$ получить $a=b$ | `le_antisymm` | `PartialOrder α` | `le_antisymm hab hba` |
| $c\le\min(a,b)$ | `le_min` | `h₁ : c ≤ a`, `h₂ : c ≤ b` | `le_min h₁ h₂` |
| $\max(a,b)\le c$ | `max_le` | `h₁ : a ≤ c`, `h₂ : b ≤ c` | `max_le h₁ h₂` |
| $a\sqcap b\le a$ | `inf_le_left` | `Lattice α` | `exact inf_le_left` |
| $c\le a\sqcap b$ | `le_inf` | `Lattice α`, две оценки | `le_inf h₁ h₂` |
| $a\le a\sqcup b$ | `le_sup_left` | `Lattice α` | `exact le_sup_left` |
| $a\sqcup b\le c$ | `sup_le` | `Lattice α`, две оценки | `sup_le h₁ h₂` |
| $a\sqcap(b\sqcup c)=(a\sqcap b)\sqcup(a\sqcap c)$ | `inf_sup_left` | `DistribLattice α` | `inf_sup_left a b c` |
| $a\sqcup(b\sqcap c)=(a\sqcup b)\sqcap(a\sqcup c)$ | `sup_inf_left` | `DistribLattice α` | `sup_inf_left a b c` |

## Делимость, модуль, расстояние

| Утверждение | Точное имя | Условия | Вызов |
|---|---|---|---|
| $a\mid b\mid c\Rightarrow a\mid c$ | `dvd_trans` | В уроках `ℕ` | `dvd_trans hab hbc` |
| $a\mid b,\ a\mid c\Rightarrow a\mid b+c$ | `dvd_add` | В уроках `ℕ` | `dvd_add hab hac` |
| Общий делитель делит gcd | `Nat.dvd_gcd` | `ha : d ∣ a`, `hb : d ∣ b` | `Nat.dvd_gcd ha hb` |
| gcd делит первый / второй аргумент | `Nat.gcd_dvd_left`, `Nat.gcd_dvd_right` | `a b : ℕ` | `Nat.gcd_dvd_left a b` |
| lcm делит общее кратное | `Nat.lcm_dvd` | `ha : a ∣ c`, `hb : b ∣ c` | `Nat.lcm_dvd ha hb` |
| Две обратные делимости дают равенство | `Nat.dvd_antisymm` | Именно `ℕ` | `Nat.dvd_antisymm hab hba` |
| $\lvert a+b\rvert \le\lvert a\rvert +\lvert b\rvert $ | `abs_add_le` | Здесь `a b : ℝ` | `abs_add_le a b` |
| $\lvert a-b\rvert =\lvert b-a\rvert $ | `abs_sub_comm` | Здесь `a b : ℝ` | `abs_sub_comm a b` |
| $d(x,z)\le d(x,y)+d(y,z)$ | `dist_triangle` | `[MetricSpace X]` | `dist_triangle x y z` |
| $d(x,y)=d(y,x)$ | `dist_comm` | `[MetricSpace X]` | `dist_comm x y` |
| $d(x,x)=0$ | `dist_self` | `[MetricSpace X]` | `dist_self x` |

Для трёх последних лемм достаточно даже `PseudoMetricSpace`: отделимость точек здесь не используется. Названные в заданиях ограничения на метод остаются в силе: справочник не заменяет требование восстановить свойство через аксиомы.

[Маршрут и повторение](README.md).
