# Lean 4: синтаксический читшит

Ориентирован на Lean **4.33.x**. Всё основное ниже работает без `mathlib`; места,
где нужен отдельный импорт, помечены явно.

## 0. Как читать формы синтаксиса

В блоках с пометкой `text` используется псевдосинтаксис в духе `man`:

| Запись | Значение |
|---|---|
| `<x>` | обязательное место: подставь сюда `x` |
| `[x]` | необязательная часть |
| `<x>...` | одна или более частей `x` |
| `[x]...` | ноль или более частей `x` |
| `x \| y` | выбрать ровно один вариант |
| `"слово"` | написать буквально |

Например:

```text
[private] def <имя> <параметр>... [: <тип>] := <выражение>
```

означает, что допустимы, например:

```lean
def answer : Nat := 42
private def add (a b : Nat) : Nat := a + b
```

**Важно:** в настоящем Lean символы `[]`, `{}`, `<>` имеют собственные значения.
Метаскобки выше действуют только в блоках `text`, а не в блоках `lean`.

## 1. Файл Lean

```text
[import <Module>]...
[namespace <Name>]
<команда>...
[end <Name>]
```

```lean
import Std

namespace Demo

def double (n : Nat) : Nat := n + n

#check double
#eval double 21

end Demo
```

- Без `import` доступно ядро и Prelude.
- `import Std` — стандартная библиотека, поставляемая вместе с Lean.
- `import Mathlib` сработает только в Lake-проекте, где `mathlib` добавлен как
  зависимость.
- Точка в имени обозначает пространство имён: `Nat.succ`, `List.map`.

## 2. Комментарии

```lean
-- до конца строки

/-
  блочный комментарий;
  может быть вложенным
-/

/-- Документирующий комментарий для следующего объявления. -/
def idNat (n : Nat) := n
```

## 3. Главные верхнеуровневые команды

```text
def     <имя> <binder>... [: <тип>] := <term>
abbrev  <имя> <binder>... [: <тип>] := <term>
theorem <имя> <binder>... : <Prop> := <proof>
lemma   <имя> <binder>... : <Prop> := <proof>
example <binder>... : <Prop> := <proof>
axiom   <имя> <binder>... : <тип>
```

```lean
def square (n : Nat) : Nat := n * n

theorem square_zero : square 0 = 0 := by
  rfl

example (n : Nat) : n = n := by
  rfl
```

- `def` создаёт определение.
- `abbrev` — почти прозрачный псевдоним.
- `theorem` и `lemma` синтаксически почти одно и то же: значение имеет тип
  `Prop` и является доказательством.
- `example` проверяется, но имени в окружение не добавляет.
- `axiom` объявляет значение без реализации/доказательства — использовать с
  пониманием того, что ты только что попросил Lean поверить тебе на слово.

Частые модификаторы:

```text
[private | protected | noncomputable | unsafe | partial] <declaration>
[@[<attribute>, ...]] <declaration>
```

```lean
private def localAnswer := 42

@[simp] theorem demo_add_zero_right (n : Nat) : n + 0 = n := by
  simp
```

## 4. Параметры: `()`, `{}`, `[]`

```text
(<x> : <T>)   явный параметр
{<x> : <T>}   неявный параметр; Lean пытается вывести его
[<x> : <T>]   экземпляр typeclass; Lean ищет его автоматически
```

```lean
def explicit (x : Nat) := x

def implicitId {α : Type} (x : α) : α := x

def equalWithInstance {α : Type} [BEq α] (a b : α) : Bool :=
  a == b
```

Несколько имён одного типа можно сгруппировать:

```lean
def add3 (a b c : Nat) := a + b + c
```

Вызов:

```lean
#check explicit 5
#check implicitId "мышь"
#check implicitId (α := Nat) 5  -- передать неявный аргумент по имени
#check @implicitId             -- показать/передавать также неявные аргументы
```

## 5. Типы функций и лямбды

```text
<A> → <B>                       функция из A в B
(<x> : <A>) → <B x>             зависимый тип функции
fun <binder>... => <term>        анонимная функция
∀ <binder>..., <Prop>            зависимая функция в Prop
```

```lean
#check Nat → Nat
#check Nat → Nat → Nat          -- Nat → (Nat → Nat)

#check fun x : Nat => x + 1
#check fun (x y : Nat) => x + y

def applyTwice (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)
```

Применение функции пишется пробелами и связывается влево:

```text
f x y      = (f x) y
A → B → C  = A → (B → C)
```

## 6. Базовые термы

### Аннотация типа и локальная переменная

```text
(<term> : <Type>)
let <name> [: <Type>] := <term>
<body>
```

```lean
def area (w h : Nat) : Nat :=
  let pixels : Nat := w * h
  pixels
```

`let` — часть выражения, а не отдельный оператор с обязательной `;`.

### `if`

```text
if <condition> then <term> else <term>
if h : <condition> then <term-using-h> else <term-using-h>
if let <pattern> := <term> then <term> else <term>
```

```lean
def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

def optionDefault {α : Type} (fallback : α) (x : Option α) : α :=
  if let some value := x then value else fallback
```

Обе ветки должны иметь один и тот же ожидаемый тип.

### `match`

```text
match <term>[, <term>]... with
| <pattern>[, <pattern>]... => <term>
| ...
```

```lean
def head? {α : Type} : List α → Option α
  | [] => none
  | x :: _ => some x

def sameBool (a b : Bool) : Bool :=
  match a, b with
  | true, true => true
  | false, false => true
  | _, _ => false
```

Функцию с сопоставлением можно писать сразу по аргументам:

```lean
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n
```

Основные паттерны:

| Паттерн | Что ловит |
|---|---|
| `_` | что угодно, значение не нужно |
| `x` | что угодно, связать с именем `x` |
| `0`, `true`, `"x"` | конкретный литерал |
| `some x`, `none` | конструктор `Option` |
| `[]`, `x :: xs` | пустой/непустой список |
| `(a, b)` | пару |
| `.red` | конструктор, тип которого понятен из контекста |

### Локальные определения через `where`

```text
def <name> ... := <body>
where
  <local-declaration>
  ...
```

```lean
def twicePlusOne (n : Nat) : Nat :=
  twice n + 1
where
  twice (x : Nat) := x + x
```

## 7. Данные

### Частые типы и литералы

| Тип | Пример |
|---|---|
| `Nat` | `0`, `42` |
| `Int` | `(-3 : Int)` |
| `Float` | `3.14` |
| `Bool` | `true`, `false` |
| `Char` | `'x'` |
| `String` | `"мышь"`, `s!"n = {n}"` |
| `Option α` | `none`, `some x` |
| `List α` | `[]`, `[a, b]`, `a :: xs` |
| `Array α` | `#[]`, `#[a, b]` |
| `α × β` | `(a, b)` |
| `Sum α β` | `Sum.inl a`, `Sum.inr b` |

Числовые литералы и многие операторы перегружены, поэтому Lean иногда нужен
ожидаемый тип:

```lean
#check (3 : Nat)
#check (3 : Int)
```

### `structure`

```text
structure <Name> [<parameters>] where
  <field> : <Type>
  ...
[deriving <Class>, ...]
```

```lean
structure Point where
  x : Int
  y : Int
deriving Repr, DecidableEq

def p : Point := { x := 10, y := 20 }
def moved : Point := { p with x := p.x + 1 }

#check p.x
#eval moved
```

Конструировать можно также как `Point.mk 10 20`. Проекции полей: `p.x`, `p.y`.

### `inductive`

```text
inductive <Name> [<parameters>] [: <Type>] where
  | <constructor> [<argument>]... [: <result-type>]
  ...
[deriving <Class>, ...]
```

```lean
inductive Color where
  | red
  | green
  | blue
deriving Repr, DecidableEq

inductive MyList (α : Type) where
  | nil
  | cons (head : α) (tail : MyList α)
deriving Repr

def favorite : Color := .green
```

`structure` по сути является частным случаем индуктивного типа с одним
конструктором и именованными полями.

## 8. `Prop`: логические обозначения

Пусть `A B : Prop`, `x y : α`, `P : α → Prop`:

| Lean | Читается | Пример типа доказательства |
|---|---|---|
| `True` | истина | `True.intro` |
| `False` | ложь | доказательства нет |
| `¬ A` | не A | `A → False` |
| `A ∧ B` | A и B | пара доказательств |
| `A ∨ B` | A или B | доказательство одной ветки |
| `A → B` | если A, то B | функция из доказательства A в B |
| `A ↔ B` | A тогда и только тогда, когда B | `(A → B) ∧ (B → A)` по смыслу |
| `∀ x, P x` | для любого x | функция, дающая `P x` для любого x |
| `∃ x, P x` | существует x | свидетель `x` и доказательство `P x` |
| `x = y` | пропозициональное равенство | обычно `rfl`/переписывание |
| `x ≠ y` | неравенство | `x = y → False` |

```lean
variable (A B : Prop)

#check A → B
#check ¬ A ∨ B
#check A ↔ B
#check ∀ n : Nat, n = n
#check ∃ n : Nat, n > 10
```

Практическая ловушка после C/C++:

| `Prop` | `Bool` |
|---|---|
| `¬ A` | `!a` |
| `A ∧ B` | `a && b` |
| `A ∨ B` | `a \|\| b` |
| `x = y` | `x == y` |
| `x ≠ y` | `x != y` |

`Prop`-выражение — утверждение, которому нужно доказательство. `Bool`-выражение
вычисляется в `true` или `false`. Lean умеет строить мосты между ними, но это не
один и тот же тип.

Отдельного конструктора/слова `Implies` в обычном синтаксисе нет:

```lean
A → B      -- импликация, когда A B : Prop
A -> B     -- допустимая ASCII-запись того же
```

При сомнении ставь скобки. Полезный минимум:

```text
¬A ∧ B     читается как (¬A) ∧ B
A ∧ B ∨ C читается как (A ∧ B) ∨ C
A → B → C читается как A → (B → C)
```

## 9. Доказательство — тоже term

```text
theorem <name> ... : <goal> := <proof-term>
theorem <name> ... : <goal> := by
  <tactic>
  ...
```

Один и тот же результат напрямую и тактиками:

```lean
theorem idProof₁ (A : Prop) : A → A :=
  fun h => h

theorem idProof₂ (A : Prop) : A → A := by
  intro h
  exact h
```

`by ...` целиком является выражением, значением которого будет построенное
доказательство.

В Infoview состояние выглядит примерно так:

```text
x : Nat
h : x = 0
⊢ x + 1 = 1
```

Выше `⊢` — доступные переменные и гипотезы, после `⊢` — текущая цель.

### Что делать по форме цели

| Цель | Типичный первый ход | Короткая term-форма |
|---|---|---|
| `A → B` | `intro h` | `fun h => ...` |
| `∀ x, P x` | `intro x` | `fun x => ...` |
| `A ∧ B` | `constructor` | `⟨proofA, proofB⟩` |
| `A ∨ B` | `left` или `right` | `Or.inl proofA` / `Or.inr proofB` |
| `∃ x, P x` | `refine ⟨witness, ?_⟩` | `⟨witness, proof⟩` |
| `A ↔ B` | `constructor` | `⟨AtoB, BtoA⟩` |
| `¬ A` | `intro h` | `fun h => ... : False` |
| `x = x` | `rfl` | `rfl` |
| цель уже есть как `h` | `exact h` / `assumption` | `h` |

```lean
theorem andSwap (A B : Prop) : A ∧ B → B ∧ A := by
  intro h
  exact ⟨h.2, h.1⟩

theorem existsLarger (n : Nat) : ∃ m : Nat, m > n := by
  refine ⟨n + 1, ?_⟩
  simp
```

### Что делать с гипотезой

```text
-- h : A ∧ B
#check h.1   -- A
#check h.2   -- B

-- h : A ∨ B
cases h with
| inl ha => ...
| inr hb => ...

-- h : ∃ x, P x
cases h with
| intro x hx => ...

-- h : x = y
rw [h]       -- заменить x на y
rw [← h]     -- заменить y на x
```

Фрагменты с `...` выше — шаблоны, не готовый компилируемый файл.

## 10. Основные тактики

```text
exact <term>                 закрыть цель данным термом
assumption                   найти точное доказательство в контексте
intro [<name>]...            ввести аргументы функции/импликации/∀
apply <function-or-theorem>  применить результат; аргументы станут целями
refine <term-with-?_>        задать каркас, `?_` превратить в новые цели
constructor                  применить конструктор цели
left | right                 выбрать ветку дизъюнкции
cases <h> with ...           разобрать значение/доказательство по конструкторам
induction <x> with ...       индукция
rfl                          рефлексивность/вычислимое равенство
rw [<rule>, ...]             переписать по равенствам/теоремам
simp [<rule-or-def>, ...]    упростить
simpa [...] using <term>     упростить цель и тип данного терма
change <new-goal>            заменить цель на определительно равную
unfold <definition>          раскрыть определение
```

Ветви `cases`/`induction`:

```lean
theorem orSwap (A B : Prop) : A ∨ B → B ∨ A := by
  intro h
  cases h with
  | inl ha => exact Or.inr ha
  | inr hb => exact Or.inl hb
```

Цепочка равенств:

```text
calc
  <a> = <b> := <proof>
  _   = <c> := <proof>
```

```lean
example (a b : Nat) (h : a = b) : a + 1 = b + 1 := by
  calc
    a + 1 = b + 1 := by rw [h]
```

Локальный факт внутри доказательства:

```lean
theorem useLocal (A B : Prop) (ha : A) (f : A → B) : B := by
  have hb : B := f ha
  exact hb
```

Комбинаторы тактик:

```text
<tactic>; <tactic>    вторую тактику применить к первой появившейся цели
<tactic> <;> <tactic> вторую тактику применить ко всем появившимся целям
```

Пока можно вообще не пользоваться ими: они хорошо сокращают код и столь же
хорошо превращают состояние целей в фарш.

## 11. `do`-нотация

```text
do
  let <x> := <pure-term>
  let <x> ← <action>
  <action-returning-Unit>
  return <term>
```

```lean
def greet : IO Unit := do
  IO.print "name: "
  let name ← IO.getLine
  IO.println s!"hello, {name}"

def main : IO Unit := do
  greet
```

- `let x := value` — обычное локальное связывание.
- `let x ← action` — выполнить действие и связать его результат с `x`.
- `←` здесь не означает присваивание.
- Отступы определяют тело `do`.

В `do` также бывают `if`, `match`, `for`, `while`, `let mut` и присваивание
`x := value`; это отдельная императивная надстройка над выражениями Lean.

## 12. Typeclass: минимальный синтаксис

```text
class <Class> (<α> : Type) where
  <method> : <type>

instance [<dependencies>] : <Class> <Type> where
  <method> := <implementation>
```

```lean
class Sized (α : Type) where
  size : α → Nat

instance : Sized String where
  size s := s.length

def getSize {α : Type} [Sized α] (x : α) : Nat :=
  Sized.size x

#synth Sized String
```

Квадратные скобки в настоящем коде означают: «найди экземпляр этого класса».

## 13. Пространства имён, секции, переменные

```lean
namespace Logic

section
  variable {A B C : Prop}

  theorem keepLeft (h : A ∧ B) : A := h.1
end

end Logic

#check Logic.keepLeft
```

```text
namespace <Name> ... end <Name>  добавить префикс к именам
section ... end                  локальная область без нового префикса
variable <binder>...             объявить параметры для следующих команд
open <Namespace>...              разрешить короткие имена
```

`variable` ничего не доказывает и не создаёт глобальную переменную времени
выполнения; он сообщает elaborator'у о параметрах текущей секции.

## 14. Диагностические команды

```lean
#check <term>        -- показать тип
#print <name>        -- показать объявление
#eval <term>         -- скомпилировать, выполнить и напечатать
#reduce <term>       -- вычислить редукцией ядра
#synth <class-type>  -- найти typeclass instance
```

```lean
#check Nat.succ
#print Nat.add
#eval [1, 2, 3].map (fun n => n * 2)
#reduce (fun n : Nat => n + 1) 4
#synth DecidableEq Nat
```

Когда непонятно, что Lean вывел, первым делом суй кусок в `#check`. Это местный
эквивалент «перестать гадать и посмотреть на тип».

## 15. Символы, которые легко перепутать

| Символ | Роль |
|---|---|
| `:` | «имеет тип» / аннотация типа |
| `:=` | тело определения, значение поля или локального `let` |
| `=` | пропозициональное равенство |
| `==` | булева проверка равенства через `BEq` |
| `=>` | отделяет параметры/паттерн от тела |
| `→` | тип функции; в `Prop` — импликация |
| `←` | bind в `do`; в `rw [← h]` — обратное направление |
| `|` | ветка `match`, конструктор `inductive`, уравнение функции |
| `∨` | логическое «или»; это не `|` |
| `.` | пространство имён, поле или сокращённый конструктор `.some` |
| `@f` | обратиться к `f`, не скрывая неявные аргументы |
| `_` | дырка для вывода типа или игнорируемый паттерн |
| `?_` | явная дырка, обычно создающая новую цель в `refine` |
| `⟨a, b⟩` | синтаксис конструктора, часто пара/`And`/`Exists` |
| `by` | начать тактический term |

Три разных «стрелки»:

```lean
fun x => x + 1       -- параметры => тело
Nat → Nat            -- тип функции
let x ← action       -- извлечь результат действия в do
```

## 16. Ввод Unicode в Lean VS Code

Набери последовательность и затем пробел/Tab:

| Ввод | Символ |
|---|---|
| `\\to` | `→` |
| `\\l` | `←` |
| `\\and` | `∧` |
| `\\or` | `∨` |
| `\\not` | `¬` |
| `\\iff` | `↔` |
| `\\forall` | `∀` |
| `\\exists` | `∃` |
| `\\ne` | `≠` |
| `\\le` | `≤` |
| `\\ge` | `≥` |
| `\\langle` | `⟨` |
| `\\rangle` | `⟩` |
| `\\alpha`, `\\beta` | `α`, `β` |

`=>`, `:=`, `->` можно печатать ASCII; `->` является допустимым вариантом `→`.
В исходниках Lean обычно используют `→`,
`←`, `∧`, `∨`, `¬`, потому что так выражение читается заметно менее проклято.

Если встретил неизвестный символ: наведи на него мышь — расширение покажет его
сокращения. Полный список открывается командой VS Code
`Lean 4: Show Unicode Input Abbreviations`.

## 17. Как разобрать длинную сигнатуру

```lean
theorem exampleSignature
    {α : Type}
    [DecidableEq α]
    (x y : α)
    (h : x = y) :
    y = x := by
  rw [h]
```

Читается слева направо:

1. `α` — неявный тип.
2. Lean должен найти алгоритм разрешимого равенства для `α`.
3. `x` и `y` — явные значения типа `α`.
4. `h` — явное доказательство `x = y`.
5. результат — доказательство `y = x`.

В развёрнутом виде смысл типа примерно такой:

```lean
{α : Type} → [DecidableEq α] → (x y : α) → x = y → y = x
```

Квадратные скобки здесь всё ещё означают автоматически искомый typeclass-
аргумент, а не обычную функцию со списком.

## 18. Минимальный порядок чтения незнакомого кода

1. Найди внешний `def` / `theorem` / `inductive` / `structure`.
2. Отдели параметры слева от последнего `:`.
3. Прочитай тип результата после `:`.
4. Только затем лезь после `:=` или внутрь `by`.
5. В `by` смотри на текущую цель `⊢ ...`, а не пытайся держать доказательство
   целиком в голове.
6. Если имя неизвестно — `#check имя`; если определение мутное — `#print имя`.

## 19. Совсем короткая шпаргалка

```lean
-- значение / функция
def f (x : A) : B := ...

-- утверждение и доказательство
theorem t (h : A) : B := by
  ...

-- функция / импликация
A → B
fun x => ...

-- логика
¬A
A ∧ B
A ∨ B
A → B
A ↔ B
∀ x, P x
∃ x, P x

-- разбор значения
match x with
| pattern => result
| _ => fallback

-- первая реакция на цель
intro x
exact h
apply theoremName
constructor
cases h with
| ... => ...
rfl
rw [h]
simp [definition]
```

## Официальные справочники

- [Lean Reference Manual: Source Files and Modules](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/)
- [Lean Reference Manual: Functions](https://lean-lang.org/doc/reference/latest/Terms/Functions/)
- [Lean Reference Manual: Pattern Matching](https://lean-lang.org/doc/reference/latest/Terms/Pattern-Matching/)
- [Lean Reference Manual: Tactic Reference](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/)
- [Lean Reference Manual: Inductive Types](https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/)
- [Lean 4 VS Code extension: Unicode input](https://github.com/leanprover/vscode-lean4/blob/master/vscode-lean4/manual/manual.md#unicode-input)
