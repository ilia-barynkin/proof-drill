import Mathlib

set_option autoImplicit false

open Set Filter Topology Function

namespace DrillLean.Topology.Lesson114

/-!
Урок 114. Предел как перенос фильтра
Источник: Mathematics in Lean, 11.1 Filters.

Предпосылки: №113; композиция и прообраз функций (№43,46).
Tendsto f F G означает map f F ≤ G, то есть ∀ V ∈ G, f ⁻¹' V ∈ F.
map переносит фильтр вперёд, comap — назад. 𝓝 x — фильтр окрестностей.
Базис фильтра сокращает проверку всех больших множеств до образующих.
Для ℝ базис 𝓝 x состоит из Ioo (x-ε) (x+ε), ε>0.
Произведение фильтров записывается F ×ˢ G; предел пары проверяется покоординатно.
EventuallyEq (u =ᶠ[F] v) означает равенство на одном большом множестве.

В каждом задании: запиши своё прочтение, затем сам theorem с параметрами
и доказательством. Ниже указаны все параметры, гипотезы и точная цель.
Пояснения и рисунки: README.md; сводка API: Cheatsheet.md.
-/

#check Filter.map_map
#check Filter.map_mono
#check Filter.map_le_iff_le_comap
#check Filter.HasBasis.tendsto_iff
#check mem_closure_iff_clusterPt

example {X Y : Type*} (f : X → Y) (F : Filter X) (G : Filter Y) :
    Tendsto f F G ↔ ∀ V ∈ G, f ⁻¹' V ∈ F := Iff.rfl

example (u v : ℕ → ℝ) (h : u =ᶠ[atTop] v) (x : ℝ) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto v atTop (𝓝 x) := tendsto_congr' h

example {α β γ : Type*} (F : Filter α) (m : γ → β) (n : β → α) :
    comap m (comap n F) = comap (n ∘ m) F := comap_comap

/- 1. compose_limits
Дано:
  {X Y Z : Type*} {F : Filter X} {G : Filter Y} {H : Filter Z} {f : X → Y} {g : Y → Z} (hf : Tendsto f F G) (hg : Tendsto g G H)
Докажи:
  Tendsto (g ∘ f) F H
Первый проход — раскрой определение и используй прообразы; затем повтори через .comp.
-/
-- Моё прочтение:
-- Здесь напиши theorem compose_limits и доказательство.

/- 2. pair_limit
Дано:
  (f : ℕ → ℝ × ℝ) (x y : ℝ)
Докажи:
  Tendsto f atTop (𝓝 (x, y)) ↔ Tendsto (Prod.fst ∘ f) atTop (𝓝 x) ∧ Tendsto (Prod.snd ∘ f) atTop (𝓝 y)

-/
-- Моё прочтение:
-- Здесь напиши theorem pair_limit и доказательство.

/- 3. real_interval_limit
Дано:
  (u : ℕ → ℝ) (x : ℝ)
Докажи:
  Tendsto u atTop (𝓝 x) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, u n ∈ Ioo (x - ε) (x + ε)

-/
-- Моё прочтение:
-- Здесь напиши theorem real_interval_limit и доказательство.

/- 4. eventual_membership_closure
Дано:
  (u : ℕ → ℝ) (s : Set ℝ) (x : ℝ) (hu : Tendsto u atTop (𝓝 x)) (hs : ∀ᶠ n in atTop, u n ∈ s)
Докажи:
  x ∈ closure s

-/
-- Моё прочтение:
-- Здесь напиши theorem eventual_membership_closure и доказательство.

/- По памяти: Восстанови порядок map f F ≤ G. Объясни, где использована невырожденность atTop. -/

end DrillLean.Topology.Lesson114
