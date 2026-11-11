# Mathematics in Lean: учебный маршрут

Практические серии по всем 13 главам [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/), согласованные с Lean и mathlib **4.34.0**.

Здесь **106 уроков**. Номера 35–54 относятся к ранее созданным сериям Sets/Functions; 55–140 добавляют остальные главы и отдельное завершение раздела 4.3. Порядок изучения задаётся таблицей и предпосылками, а не простым увеличением номера файла.

## Главы, уроки и читшиты

| Глава источника | Пояснения и порядок работы | Номера уроков | Читшит |
|---|---|---|---|
| [1. Введение](https://leanprover-community.github.io/mathematics_in_lean/C01_Introduction.html) | [Introduction](Introduction/README.md) | 55–56 | [Introduction](Introduction/Cheatsheet.md) |
| [2. Основы](https://leanprover-community.github.io/mathematics_in_lean/C02_Basics.html) | [Basics](Basics/README.md) | 57–63 | [Basics](Basics/Cheatsheet.md) |
| [3. Логика](https://leanprover-community.github.io/mathematics_in_lean/C03_Logic.html) | [Logic](Logic/README.md) | 64–71 | [Logic](Logic/Cheatsheet.md) |
| [4. Множества и функции](https://leanprover-community.github.io/mathematics_in_lean/C04_Sets_and_Functions.html) | [Sets](Sets/README.md), [Functions](Functions/README.md), [SchroederBernstein](SchroederBernstein/README.md) | 35–42, 43–54, 138–140 | [Sets](Sets/Cheatsheet.md), [Functions](Functions/Cheatsheet.md), [SchroederBernstein](SchroederBernstein/Cheatsheet.md) |
| [5. Элементарная теория чисел](https://leanprover-community.github.io/mathematics_in_lean/C05_Elementary_Number_Theory.html) | [NumberTheory](NumberTheory/README.md) | 72–78 | [NumberTheory](NumberTheory/Cheatsheet.md) |
| [6. Дискретная математика](https://leanprover-community.github.io/mathematics_in_lean/C06_Discrete_Mathematics.html) | [Discrete](Discrete/README.md) | 79–85 | [Discrete](Discrete/Cheatsheet.md) |
| [7. Структуры](https://leanprover-community.github.io/mathematics_in_lean/C07_Structures.html) | [Structures](Structures/README.md) | 86–91 | [Structures](Structures/Cheatsheet.md) |
| [8. Иерархии](https://leanprover-community.github.io/mathematics_in_lean/C08_Hierarchies.html) | [Hierarchies](Hierarchies/README.md) | 92–97 | [Hierarchies](Hierarchies/Cheatsheet.md) |
| [9. Группы и кольца](https://leanprover-community.github.io/mathematics_in_lean/C09_Groups_and_Rings.html) | [GroupsRings](GroupsRings/README.md) | 98–104 | [GroupsRings](GroupsRings/Cheatsheet.md) |
| [10. Линейная алгебра](https://leanprover-community.github.io/mathematics_in_lean/C10_Linear_Algebra.html) | [LinearAlgebra](LinearAlgebra/README.md) | 105–112 | [LinearAlgebra](LinearAlgebra/Cheatsheet.md) |
| [11. Топология](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html) | [Topology](Topology/README.md) | 113–121 | [Topology](Topology/Cheatsheet.md) |
| [12. Дифференциальное исчисление](https://leanprover-community.github.io/mathematics_in_lean/C12_Differential_Calculus.html) | [DifferentialCalculus](DifferentialCalculus/README.md) | 122–129 | [DifferentialCalculus](DifferentialCalculus/Cheatsheet.md) |
| [13. Интегрирование и теория меры](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html) | [MeasureIntegration](MeasureIntegration/README.md) | 130–137 | [MeasureIntegration](MeasureIntegration/Cheatsheet.md) |

В каждом README указано соответствие разделов книги урокам. Продвинутые фрагменты явно различают применение готового результата и самостоятельное восстановление доказательства. Читшиты содержат точные имена лемм, условия и направления применения.

## Как выбрать порядок

| Этап | Перед началом | Результат |
|---|---|---|
| Introduction → Basics → Logic | Школьная алгебра; определения нужных объектов вводятся в уроках | Работа с типами, гипотезами, кванторами, равенствами и неравенствами |
| Sets → Functions | Базовая логика | Множества, свидетели, образы/прообразы, инъекции, сюръекции и обратные |
| NumberTheory → Discrete | Basics, Logic; для Finset — Sets | Индукция, рекурсия, простые числа, конечные множества и подсчёт |
| Structures → Hierarchies | Функции, определения и простые доказательства | Собственные объекты, классы типов, морфизмы и подобъекты |
| GroupsRings → LinearAlgebra | Structures, Hierarchies; конечные типы из Discrete | Алгебраические структуры, линейные отображения, матрицы, базисы и размерность |
| Topology → DifferentialCalculus → MeasureIntegration | Логика, множества, функции; для нормированных пространств — нужные уроки LinearAlgebra | Фильтры, непрерывность, производные, интегралы и меры |
| SchroederBernstein | Sets, Functions и индукция из NumberTheory | Поэтапное доказательство существования биекции из двух инъекций |

Математические предпосылки каждого отдельного урока перечислены в его заголовке. Например, перед применением линейной производной нужно различать обычную функцию и непрерывное линейное отображение; это отдельный подготовительный шаг.

## Работа с одним уроком

1. Прочитай цель и новые определения. В непонятном месте открой соответствующее пояснение в README.
2. Пройди готовые примеры по строкам и проследи изменения InfoView.
3. Для каждого задания сначала запиши своё прочтение утверждения, затем собственную сигнатуру и доказательство.
4. Когда упражнение явно просит оба способа, докажи факт через определения и затем вызовом именованной леммы.
5. Закрой примеры, ответь на вопросы по памяти и вернись к указанным заданиям через несколько занятий.

Задачи даны в комментариях. Поэтому сборка исходного урока проверяет готовые примеры, а решение задач проверяется только после добавления твоих теорем. `sorry` оставляет недоказанное утверждение.

Память на лемму включает её **условия, утверждение, направление и имя**. Например,

$$
\operatorname{Injective}(f)\Longrightarrow f^{-1}[f[s]]=s,
\qquad
\operatorname{Surjective}(f)\Longrightarrow f[f^{-1}[u]]=u.
$$

Перестановка условий меняет смысл. Именно такие различия отрабатываются на повторении и контрпримерах.

## Проверка

Из корня репозитория можно проверить отдельную серию:

```sh
lake build DrillLean.LinearAlgebra.All
```

Или весь маршрут по книге:

```sh
lake build DrillLean.MathematicsInLean
```

Готовые примеры и имена лемм проверены на закреплённой версии Lean/mathlib. Условия упражнений проверены отдельными полными доказательствами. Ссылки, формулы LaTeX и схемы проверены при подготовке курса.

Проверочные доказательства упражнений не включены в учебные файлы. Иллюстрации находятся в `figures/` внутри соответствующей серии; математические формулы в README и читшитах записаны в LaTeX.

## Источник и адаптация

Основа — [Mathematics in Lean](https://github.com/leanprover-community/mathematics_in_lean), проект Lean Prover Community. Его примеры адаптированы к самостоятельным урокам: изменены имена и организация, добавлены русские пояснения, задания на повторение и схемы. Лицензия исходного материала — [Apache 2.0](LICENSE-MathematicsInLean).
