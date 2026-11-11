import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DrillLean.GroupsRings.Lesson103

/-!
Урок 103. Китайская теорема об остатках
Источник: Mathematics in Lean, C09 §9.2: CRT for ideals, finite coprimality, ZMod CRT.
Перед началом: 102; конечные суммы/произведения, семейства, биективность.

В кольце идеалов `IsCoprime I J` означает I+J=⊤, а не I∩J=⊥.
Естественное отображение R/(⋂ Iᵢ) → ∏ R/Iᵢ отправляет [x] в семейство [x]ᵢ.
Оно инъективно без условий взаимной простоты; для общей теоремы о сюръективности
достаточны конечность семейства и попарная взаимная простота. `⨅ i, I i` — пересечение семейства идеалов,
`Π i, R ⧸ I i` — тип зависимых функций с покоординатными операциями.
`Ideal.quotientInfRingEquivPiQuotient` упаковывает КТО как изоморфизм.
Здесь конструируется естественное отображение, отдельно проверяются его координаты
и инъективность; общий аргумент сюръективности с селекторами eᵢ разбирается в README.

В заданиях сформулируй собственное прочтение, затем напиши theorem с указанным
именем, всеми параметрами и точной целью. Контракты ниже — комментарии, а не
готовые объявления. Разрешено использовать библиотечные леммы и ранее доказанное.
Пояснения: README.md. Опорные имена: Cheatsheet.md.
-/

#check Ideal.ker_Pi_Quotient_mk
#check Ideal.injective_lift_iff
#check Ideal.isCoprime_iff_sup_eq
#check Ideal.quotientInfRingEquivPiQuotient
#check ZMod.prodEquivPi

variable {R ι : Type*} [CommRing R]
def residues (I : ι → Ideal R) : (R ⧸ ⨅ i, I i) →+* Π i, R ⧸ I i :=
  Ideal.Quotient.lift (⨅ i, I i) (RingHom.pi fun i => Ideal.Quotient.mk (I i))
    (by simp [← RingHom.mem_ker, Ideal.ker_Pi_Quotient_mk])
example (I : ι → Ideal R) (x : R) (i : ι) :
    residues I (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk (I i) x := rfl
noncomputable example [Fintype ι] (I : ι → Ideal R)
    (h : ∀ i j, i ≠ j → IsCoprime (I i) (I j)) :
    (R ⧸ ⨅ i, I i) ≃+* Π i, R ⧸ I i :=
  Ideal.quotientInfRingEquivPiQuotient I h

/- 1. residues_injective

Дано и точная цель (включая все дополнительные условия):
  (I : ι → Ideal R) : Function.Injective (residues I)

-/
-- Моё прочтение:
-- Здесь напиши theorem residues_injective с собственными параметрами и доказательством.

/- 2. coprime_spans

Дано и точная цель (включая все дополнительные условия):
  (I J : Ideal R) (h : IsCoprime I J) : I ⊔ J = ⊤

-/
-- Моё прочтение:
-- Здесь напиши theorem coprime_spans с собственными параметрами и доказательством.

/- 3. crt_has_preimage

Дано и точная цель (включая все дополнительные условия):
  [Fintype ι] (I : ι → Ideal R) (h : ∀ i j, i ≠ j → IsCoprime (I i) (I j)) (y : Π i, R ⧸ I i) : ∃ x, Ideal.quotientInfRingEquivPiQuotient I h x = y
Применение готовой КТО; не утверждение, что её общая сюръективность здесь доказана заново.
-/
-- Моё прочтение:
-- Здесь напиши theorem crt_has_preimage с собственными параметрами и доказательством.

/- 4. integer_crt

Дано и точная цель (включая все дополнительные условия):
  [Fintype ι] (a : ι → ℕ) (h : ∀ i j, i ≠ j → (a i).Coprime (a j)) : Nonempty (ZMod (∏ i, a i) ≃+* Π i, ZMod (a i))

-/
-- Моё прочтение:
-- Здесь напиши theorem integer_crt с собственными параметрами и доказательством.

/- Проверка по памяти.
Объясни, почему нулевые координаты означают принадлежность пересечению. Через неделю восстанови residues_injective; назови оба условия сюръективности.
-/

end DrillLean.GroupsRings.Lesson103
