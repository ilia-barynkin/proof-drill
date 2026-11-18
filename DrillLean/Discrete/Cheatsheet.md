# Дискретная математика: типы, условия и леммы

Контекст: `import Mathlib`, `open BigOperators Finset`. Ниже `s t : Finset α`, если не указан другой тип. `[DecidableEq α]` нужен операциям, которые сравнивают элементы; `[DecidablePred P]` — фильтру по `P : α → Prop`. Эти экземпляры не утверждают конечность всего `α`.

Если `e : A ↔ B`, то `e.mp` переводит доказательство `A` в `B`, а `e.mpr` — обратно. Поэтому сначала сопоставь сторону эквивалентности с имеющимся доказательством, затем выбирай направление.

## Наборы и принадлежность

| Назначение | Имя | Данные и заключение |
|---|---|---|
| Равенство по принадлежности | `Finset.ext` | При `h : ∀ x, x ∈ s ↔ x ∈ t` терм `Finset.ext h` доказывает `s = t`; тактика `ext x` создаёт цель о произвольном `x` |
| Пересечение | `Finset.mem_inter` | При `[DecidableEq α]`: `x ∈ s∩t ↔ x ∈ s ∧ x ∈ t` |
| Объединение | `Finset.mem_union` | При `[DecidableEq α]`: `x ∈ s∪t ↔ x ∈ s ∨ x ∈ t` |
| Разность | `Finset.mem_sdiff` | При `[DecidableEq α]`: `x ∈ s \ t ↔ x ∈ s ∧ x ∉ t` |
| Фильтр | `Finset.mem_filter` | При `[DecidablePred P]`: `x ∈ s.filter P ↔ x ∈ s ∧ P x`; из `hx` и `hP` доказательство собирается как `Finset.mem_filter.mpr ⟨hx, hP⟩` |
| Образ | `Finset.mem_image` | Для `f : α → β`, `[DecidableEq β]`: `y ∈ s.image f ↔ ∃ x ∈ s, f x = y`. Выбранный `x` — прообраз, остальные части — доказательства |
| Образ образа | `Finset.image_image` | При `f : α → β`, `g : β → γ` и разрешимых равенствах в `β,γ`: `(s.image f).image g = s.image (fun x => g (f x))` |
| Набор подмножеств | `Finset.mem_powerset` | `t ∈ s.powerset ↔ t ⊆ s`; элемент powerset сам имеет тип Finset |
| Объединение семейства | `Finset.mem_biUnion` | Для `f : α → Finset β`, `[DecidableEq β]`: `y ∈ s.biUnion f ↔ ∃ x ∈ s, y ∈ f x` |
| Свойство выбранного элемента | `Classical.choose_spec` | При `h : s.Nonempty` терм `Classical.choose h : α` выбирает элемент, а `Classical.choose_spec h` доказывает его принадлежность `s` |
| Минимум не больше элемента | `Finset.min'_le` | При `[LinearOrder α]` и `hx : x ∈ s` вызов `Finset.min'_le s x hx` доказывает сравнение с `s.min'`; принадлежность также обеспечивает непустоту |
| Переход к списку | `Finset.mem_toList` | `x ∈ s.toList ↔ x ∈ s`; теорема не задаёт порядок полученного списка |
| Произведение после вставки | `Finset.prod_insert` | Для `f : α → M`, `[CommMonoid M]`, `[DecidableEq α]`, `ha : a ∉ s`: произведение по `insert a s` равно `f a * ∏ x ∈ s, f x` |

## Мощности наборов

Значения `s.card` лежат в `ℕ`. При упоминании `↑s : Set α` конечный набор рассматривается как множество, чтобы применить предикаты вроде `Set.InjOn`.

| Формула или смысл | Имя | Условия и применение |
|---|---|---|
| $\lvert s\times t\rvert=\lvert s\rvert\lvert t\rvert$ | `Finset.card_product` | Для `s : Finset α`, `t : Finset β` терм `Finset.card_product s t` относится к `s ×ˢ t` |
| $\lvert s\cup t\rvert=\lvert s\rvert+\lvert t\rvert-\lvert s\cap t\rvert$ | `Finset.card_union` | `[DecidableEq α]`; разность натуральная |
| Мощности непересекающихся наборов складываются | `Finset.card_union_of_disjoint` | При `h : Disjoint s t` терм `Finset.card_union_of_disjoint h` убирает член пересечения |
| Инъективный образ сохраняет мощность | `Finset.card_image_of_injective` | `[DecidableEq β]`, `hf : Function.Injective f`; вызов `Finset.card_image_of_injective s hf` |
| Достаточно инъективности на наборе | `Finset.card_image_of_injOn` | `[DecidableEq β]`, `hf : Set.InjOn f (↑s : Set α)`; вызов `Finset.card_image_of_injOn hf` |
| Мощность объединения слоёв | `Finset.card_biUnion` | При `f : α → Finset β`, `[DecidableEq β]` и `h : (↑s).PairwiseDisjoint f`: `(s.biUnion f).card = ∑ i ∈ s, (f i).card` |
| Сумма индексов | `Finset.sum_range_id` | `Finset.sum_range_id n` утверждает $\sum_{i<n}i=n(n-1)/2$; индекс `n` не включён |
| Мощность через соответствие | `Finset.card_bij` | Нужны отображение элементов `s`, попадание в `t`, инъективность на `s` и прообраз каждого элемента `t`; отображение может принимать доказательство принадлежности аргумента |

Глобальная инъективность достаточна, но для конечного образа можно использовать более слабое условие на исходном наборе. Непересекаемость слоёв — отдельное условие, не следующее из их конечности.

## Мощности типов

В этих строках перечисление всего типа задаётся экземпляром `Fintype`. Пустые типы разрешены; `[Nonempty α]` не требуется без дополнительной причины.

| Имя | Достаточный контекст | Заключение |
|---|---|---|
| `Fintype.card_coe` | `s : Finset α`, доступна конечность типа `↥s` | `Fintype.card ↥s = s.card` |
| `Fintype.card_congr` | `[Fintype α] [Fintype β]`, `e : α ≃ β` | `Fintype.card_congr e : Fintype.card α = Fintype.card β` |
| `Fintype.card_prod` | `[Fintype α] [Fintype β]` | Мощность `α × β` — произведение мощностей |
| `Fintype.card_sum` | `[Fintype α] [Fintype β]` | Мощность `α ⊕ β` — сумма мощностей |
| `Fintype.card_fun` | `[Fintype α] [Fintype β] [DecidableEq α]` | Мощность `α → β` равна `Fintype.card β ^ Fintype.card α` |
| `Fintype.card_pi` | `[Fintype I] [DecidableEq I]`, `γ : I → Type*`, `[∀ i, Fintype (γ i)]` | Мощность `(i : I) → γ i` — произведение мощностей `γ i` |
| `Fintype.card_sigma` | `[Fintype I]`, `γ : I → Type*`, `[∀ i, Fintype (γ i)]` | Мощность `Σ i, γ i` — сумма мощностей `γ i` |

`DecidableEq I` в формуле для зависимых функций требуется выбранной реализации перечисления. Классическая логика может предоставить экземпляр; это не условие непустоты индексов.

## Подсчёт и рекурсивные данные

| Имя | Контекст | Что можно заключить |
|---|---|---|
| `Finset.sum_comm` | Два конечных набора, функция двух аргументов со значениями в аддитивном коммутативном моноиде | Порядок сумм можно переставить, сохранив оба набора и значение каждой пары |
| `Finset.sum_le_sum` | Например, вещественные или натуральные значения; `h : ∀ x ∈ s, f x ≤ g x` | Сумма `f` по `s` не больше суммы `g` по тому же `s` |
| `Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to` | `f : α → β`, `[DecidableEq β]`, `hf : ∀ x ∈ s, f x ∈ t`, `hn : t.card * n < s.card` | Существует `y ∈ t` с `n < (s.filter (fun x => f x = y)).card` |
| `Finset.one_lt_card` | `s : Finset α` | `1 < s.card ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b` |
| `Nat.coprime_self_add_right` | `m n : ℕ` | `m.Coprime (m+n) ↔ m.Coprime n`; частный пример с `n=1` подготовлен в №83 |
| `List.append_assoc` | `as bs cs : List α` | `(as ++ bs) ++ cs = as ++ (bs ++ cs)` |
| `List.cons.inj` | `h : a :: as = b :: bs` | `List.cons.inj h : a = b ∧ as = bs` |
| `max_le` | Например, `a b c : ℕ`, `ha : a ≤ c`, `hb : b ≤ c` | `max_le ha hb : max a b ≤ c` |

Учебные `app`, `mmap`, `rev` из №84 и `BinTree.size`, `depth`, `flip`, `PropForm.eval`, `vars`, `subst` из №85 находятся в пространствах имён своих уроков. Сначала установи, какое определение стоит в выражении: библиотечное имя с похожим смыслом не переписывает учебную функцию без доказанной связи.
