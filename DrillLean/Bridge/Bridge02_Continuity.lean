import Mathlib

open Filter
open scoped Topology

set_option autoImplicit false

namespace BridgeContinuity

/-!
  BRIDGE 02 — ContinuousAt, Continuous и Tendsto

  ТРИ УРОВНЯ ОДНОЙ КАРТИНЫ:

  1. Tendsto u atTop (𝓝 a)
     последовательность u n стремится к a;

  2. ContinuousAt f a
     f непрерывна В ОДНОЙ точке a;

  3. Continuous f
     f непрерывна ВО ВСЕХ точках.

  Ключевое тождество ПО ОПРЕДЕЛЕНИЮ:

     ContinuousAt f a
       ↔ Tendsto f (𝓝 a) (𝓝 (f a)).

  То есть ContinuousAt — не независимая новая теория;
  это частный вид Tendsto с входным фильтром 𝓝 a.
  Поэтому ContinuousAt.tendsto даёт тот же Tendsto.

  ЦЕПОЧКА КОМПОЗИЦИИ:

     ℕ --u--> ℝ --f--> ℝ
       atTop  → 𝓝 a → 𝓝 (f a)

  Из hu : Tendsto u atTop (𝓝 a)
  и hf : ContinuousAt f a
  получается предел f ∘ u по правилу Tendsto.comp.
  Запись: hf.tendsto.comp hu.

  Направление композиций: сначала u, потом f,
  но hf стоит СЛЕВА от .comp, потому что это внешняя функция.

  ОБРАТНАЯ ЗАДАЧА:
  Чтобы доказать ContinuousAt f a по последовательностям,
  НЕДОСТАТОЧНО показать результат для одной данной u.
  Нужно доказать его ДЛЯ ЛЮБОЙ u, сходящейся к a.
  На ℝ этот критерий верен, в mathlib он называется
  tendsto_nhds_iff_seq_tendsto.

  И ещё тонкость для Lesson26–27:
  фильтр 𝓝 a включает саму точку a. Если две функции
  совпадают при x ≠ a, этого НЕ достаточно для их равенства
  на фильтре 𝓝 a, если значения в a различаются.
  Поэтому не надо бездумно применять ContinuousAt.congr
  к функциям, отличающимся в единственной точке.
-/

#check ContinuousAt.tendsto
#check Continuous.continuousAt
#check continuous_iff_continuousAt
#check tendsto_nhds_iff_seq_tendsto

/- ПРИМЕР 1. ContinuousAt — это Tendsto с окрестностями.
   Iff.rfl работает, потому что определения совпадают.
-/
example (f : ℝ → ℝ) (a : ℝ) :
    ContinuousAt f a ↔ Tendsto f (𝓝 a) (𝓝 (f a)) :=
  Iff.rfl

/- ПРИМЕР 2. Уже знакомая композиция непрерывности и предела.
   Здесь u дана заранее; её не требуется «доставать» из hf.
-/
example (f : ℝ → ℝ) (u : ℕ → ℝ) (a : ℝ)
    (hf : ContinuousAt f a)
    (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (f ∘ u) atTop (𝓝 (f a)) := by
  exact hf.tendsto.comp hu

/- ПРИМЕР 3. Глобальная непрерывность — непрерывность
   в каждой точке. Здесь нет последовательностей вообще.
-/
example (f : ℝ → ℝ)
    (h : ∀ a : ℝ, ContinuousAt f a) : Continuous f := by
  exact continuous_iff_continuousAt.mpr h

/- ПРИМЕР 4. ОБРАТНЫЙ переход от всех последовательностей
   к непрерывности в точке — тот самый пропущенный мост
   из Lesson25. Обрати внимание на квантор ∀ u.
-/
example (f : ℝ → ℝ) (a : ℝ)
    (h : ∀ u : ℕ → ℝ,
      Tendsto u atTop (𝓝 a) →
      Tendsto (f ∘ u) atTop (𝓝 (f a))) :
    ContinuousAt f a := by
  change Tendsto f (𝓝 a) (𝓝 (f a))
  exact tendsto_nhds_iff_seq_tendsto.mpr h

/- УПРАЖНЕНИЕ 1. global_continuity_sends_limits

   Пусть f : ℝ → ℝ, u : ℕ → ℝ, a : ℝ.
   Известно:
     Continuous f
     Tendsto u atTop (𝓝 a)

   Докажи:
     Tendsto (fun n => f (u n)) atTop (𝓝 (f a))

   Сначала получи ContinuousAt f a, затем воспользуйся
   композицией Tendsto. В примере 2 была только ContinuousAt.
-/
theorem global_continuity_sends_limits
  (f : ℝ -> ℝ)
  (u : ℕ -> ℝ)
  (a : ℝ)
  (hf: Continuous f)
  (hu: Tendsto u atTop (𝓝 a)) :
  Tendsto (fun n => f (u n)) atTop (𝓝 (f a)) := by
  have h:= continuous_iff_continuousAt.mp hf a
  exact h.tendsto.comp hu

/- УПРАЖНЕНИЕ 2. seq_rule_implies_global_continuity

   Пусть f : ℝ → ℝ.
   Известно: для любой точки a : ℝ и любой u : ℕ → ℝ,
     Tendsto u atTop (𝓝 a)
   влечёт
     Tendsto (f ∘ u) atTop (𝓝 (f a)).

   Докажи:
     Continuous f

   Два разных перехода:
     последовательный критерий -> ContinuousAt;
     все ContinuousAt -> Continuous.
   Обрати внимание на ОБА квантора всеобщности.
-/

theorem seq_rule_implies_global_continuity
  (f : ℝ -> ℝ)
  (ha : ∀ a : ℝ, ∀ u : ℕ -> ℝ, Tendsto u atTop (𝓝 a) ->
    Tendsto (f ∘ u) atTop (𝓝 (f a))) :
    Continuous f := by
    apply continuous_iff_continuousAt.mpr
    change ∀ a : ℝ, Tendsto f (𝓝 a) (𝓝 (f a))
    intro a
    specialize ha a
    apply tendsto_nhds_iff_seq_tendsto.mpr ha



/- УПРАЖНЕНИЕ 3. continuous_composition_at_point

   Пусть f g : ℝ → ℝ и a : ℝ.
   Известно:
     ContinuousAt f a
     ContinuousAt g (f a)

   Докажи:
     ContinuousAt (fun x => g (f x)) a

   Выбери один способ:
   (а) через три фильтра и Tendsto.comp;
   (б) через ContinuousAt.comp' (тип можно посмотреть #check).
   Не нужны ε-δ и предельные оценки.
-/

theorem continuous_composition_at_point
  (f g : ℝ -> ℝ)
  (a : ℝ)
  (hf : ContinuousAt f a)
  (hg : ContinuousAt g (f a)) :
  ContinuousAt (fun x => g (f x)) a := by
    exact ContinuousAt.comp' hg hf


/- УПРАЖНЕНИЕ 4. sequence_with_replaced_prefix

   Пусть f : ℝ → ℝ, u v : ℕ → ℝ, a : ℝ.
   Известно:
     ContinuousAt f a
     Tendsto u atTop (𝓝 a)
     u =ᶠ[atTop] v

   Докажи:
     Tendsto (fun n => f (v n)) atTop (𝓝 (f a))

   Используй Bridge01 и Bridge02 вместе.
   Не нужно превращать этот предел в ε-N форму.
-/

theorem sequence_with_replaced_prefix
  (f : ℝ -> ℝ)
  (u v : ℕ -> ℝ)
  (a : ℝ)
  (hf : ContinuousAt f a)
  (hu : Tendsto u atTop (𝓝 a))
  (huv: u =ᶠ[atTop] v) :
  Tendsto (fun n => f (v n)) atTop (𝓝 (f a)) := by
    have d:= hu.congr' huv
    refine hf.tendsto.comp d

end BridgeContinuity
