# Дискретная математика: точный словарь

Контекст коротких примеров: `import Mathlib`, `open BigOperators Finset`. Для операций, сравнивающих элементы, нужен `[DecidableEq α]`; для `filter P` — `[DecidablePred P]`. В доказательстве можно написать `classical`. Таблица не добавляет математических предпосылок конечности всему типу там, где достаточно отдельного набора.

## Наборы и их спецификации

| Математика | Точное имя | Применение и условия |
|---|---|---|
| Равенство по принадлежности | `Finset.ext` | `ext x` |
| Принадлежность пересечению/объединению/разности | `Finset.mem_inter`, `Finset.mem_union`, `Finset.mem_sdiff` | `simp only [...]`; дают `∧`, `∨`, `∧ ¬` |
| $x\in\operatorname{filter}(P,s)\leftrightarrow x\in s\land P(x)$ | `Finset.mem_filter` | `Finset.mem_filter.mp h` / `.mpr ⟨hx,hP⟩` |
| Свидетель образа | `Finset.mem_image` | `rcases Finset.mem_image.mp h with ⟨x,hx,hxy⟩` |
| Образ композиции | `Finset.image_image` | `exact Finset.image_image` при цели образа образа |
| $t\in\mathcal P(s)\leftrightarrow t\subseteq s$ | `Finset.mem_powerset` | `Finset.mem_powerset.mp h` |
| $y\in\bigcup_{x\in s}f(x)\leftrightarrow\exists x\in s,y\in f(x)$ | `Finset.mem_biUnion` | `Finset.mem_biUnion.mp h` |
| Принадлежность выбранному элементу | `Classical.choose_spec` | `h:s.Nonempty`; `Classical.choose_spec h` |
| $\min(s)\le x$ при $x\in s$ | `Finset.min'_le` | `Finset.min'_le s x hx`; `s.Nonempty` нужен в целевом `min'` |
| Принадлежность списку элементов | `Finset.mem_toList` | `exact Finset.mem_toList`; порядок списка не каноничен |
| Произведение при добавлении элемента | `Finset.prod_insert` | `rw [Finset.prod_insert ha]`; существенно `ha:a∉s` |

## Мощности

| Математика | Точное имя | Условия / вызов |
|---|---|---|
| $|s\times t|=|s||t|$ | `Finset.card_product` | `rw [Finset.card_product]` |
| $|s\cup t|=|s|+|t|-|s\cap t|$ | `Finset.card_union` | Вычитание в ℕ; `rw [Finset.card_union]` |
| $|s\cup t|=|s|+|t|$ | `Finset.card_union_of_disjoint` | `h:Disjoint s t`; `rw [Finset.card_union_of_disjoint h]` |
| $|f[s]|=|s|$ | `Finset.card_image_of_injective` | `hf:Function.Injective f`; `Finset.card_image_of_injective s hf` |
| То же при локальной инъективности | `Finset.card_image_of_injOn` | `hf:Set.InjOn f s`; `Finset.card_image_of_injOn hf` — математически достаточно |
| Мощность объединения слоёв | `Finset.card_biUnion` | Нужна попарная непересекаемость слоёв с индексами из исходного набора |
| $\sum_{i<n}i=n(n-1)/2$ | `Finset.sum_range_id` | `Finset.sum_range_id n`; проверь верхнюю границу |
| Мощность типа элементов набора | `Fintype.card_coe` | `by simp` для `Fintype.card ↥s=s.card` |
| Равные мощности эквивалентных типов | `Fintype.card_congr` | `Fintype.card_congr e`, `e:α≃β`; `[Fintype α] [Fintype β]` |
| Типы произведения / суммы / функций | `Fintype.card_prod`, `Fintype.card_sum`, `Fintype.card_fun` | `simp` |
| Зависимое произведение / сумма | `Fintype.card_pi`, `Fintype.card_sigma` | Конечный индекс и конечный каждый слой; для `card_pi` также `[DecidableEq I]`; `exact Fintype.card_pi` или `...card_sigma` |
| Биекция двух Finset | `Finset.card_bij` | Карта, попадание, инъективность на наборе, достижимость; смотри тип перед `apply` |

Для `card_image_of_injective` глобальная инъективность — достаточное библиотечное условие, но не необходимое: за пределами набора функция может склеивать значения. Формулы для конечных типов допускают пустоту. Не добавляй `[Nonempty α]` без математической причины.

## Подсчёт и структуры

| Назначение | Имя | Как читать |
|---|---|---|
| Поменять две конечные суммы местами | `Finset.sum_comm` | Одно отношение, одинаковые пары |
| Сравнить суммы почленно | `Finset.sum_le_sum` | Доказательство `∀ x∈s, f x≤g x` |
| Слой с числом элементов больше заданного | `Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to` | Требуются строгое неравенство общей мощности и попадание функции в набор значений |
| Два разных элемента | `Finset.one_lt_card` | `rw [Finset.one_lt_card] at h`; появляются принадлежности и неравенство |
| Соседние натуральные взаимно просты | `Nat.coprime_self_add_right` | `by simp [Nat.coprime_self_add_right]`; обратный порядок через `.symm` |
| Ассоциативность стандартного `++` | `List.append_assoc` | `simp [List.append_assoc]` |
| Равенство конструкторов cons | `List.cons.inj` | Из равенства получить равенство голов и хвостов |
| Максимум не больше общей границы | `max_le` | `max_le hl hr` |

В №84 `app`, `mmap`, `rev` — собственные определения: библиотечные леммы для `List.append`, `List.map`, `List.reverse` не переписывают их автоматически. В №85 `BinTree.size`, `depth`, `flip` и `PropForm.eval`, `vars`, `subst` локальны; сначала раскрывай нужное определение, затем применяй индуктивные гипотезы.

Для зависимого произведения `[DecidableEq I]` — условие вычислимого перечисления в этой записи `Fintype`, а не дополнительное математическое ограничение. При классической логике экземпляр можно предоставить отдельно до формулировки.
