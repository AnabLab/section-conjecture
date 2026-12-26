import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import SectionConjecture.Standard.RingFormula

/-!
# Transfer of properties of a definable valuation ring

Let `D` be a predicate on the elements of fields that is given by a formula of the language of
rings (`IsRingPredicate D`). If `D` defines a valuation ring `V` in a field `K`, it defines a
valuation ring in every field elementarily equivalent to `K`
(`exists_valuationSubring_of_isRingPredicate`), and the two valuation rings share the properties
that sentences about the valued field express: Henselianity
(`henselianLocalRing_of_elementarilyEquivalent`), the number of values in `[|p|, 1)`
(`finite_and_natCard_of_elementarilyEquivalent`), the Presburger axioms for the value group
(`presburger_of_elementarilyEquivalent`) and the theory of the residue field
(`residueField_elementarilyEquivalent`). The last one is an instance of the reduction theorem
for interpretations, W. Hodges, *Model theory*, CUP 1993, Theorem 5.3.2.
-/

namespace SectionConjecture.Standard

open FirstOrder FirstOrder.Language Polynomial

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {α : Type} {D : ∀ (F : Type) [Field F], F → Prop}

/-- `|x| ≤ |y|` for the valuation whose valuation ring is defined by `D`. -/
def ValueLE (D : ∀ (F : Type) [Field F], F → Prop) (F : Type) [Field F] (x y : F) : Prop :=
  ∃ z : F, D F z ∧ z * y = x

/-- `|x| = |y|` for the valuation whose valuation ring is defined by `D`. -/
def ValueEq (D : ∀ (F : Type) [Field F], F → Prop) (F : Type) [Field F] (x y : F) : Prop :=
  ValueLE D F x y ∧ ValueLE D F y x

/-- `|x| < 1` for the valuation whose valuation ring is defined by `D`. -/
def ValueLTOne (D : ∀ (F : Type) [Field F], F → Prop) (F : Type) [Field F] (x : F) : Prop :=
  ¬ ValueLE D F 1 x

section Semantics

variable {F : Type} [Field F] {W : ValuationSubring F}

theorem valueLE_iff (hW : ∀ x, x ∈ W ↔ D F x) (x y : F) :
    ValueLE D F x y ↔ W.valuation x ≤ W.valuation y := by
  simp [ValueLE, ValuationSubring.valuation_le_iff, hW]

theorem valueEq_iff (hW : ∀ x, x ∈ W ↔ D F x) (x y : F) :
    ValueEq D F x y ↔ W.valuation x = W.valuation y := by
  rw [ValueEq, valueLE_iff hW, valueLE_iff hW, le_antisymm_iff]

theorem valueLTOne_iff (hW : ∀ x, x ∈ W ↔ D F x) (x : F) :
    ValueLTOne D F x ↔ W.valuation x < 1 := by
  rw [ValueLTOne, valueLE_iff hW, map_one, not_le]

end Semantics

section Formulas

variable {s t : ∀ (F : Type) [Field F], (α → F) → F}

theorem IsRingPredicate.valueLE (hD : IsRingPredicate D) (hs : IsRingTerm s)
    (ht : IsRingTerm t) : IsRingFormula fun F _ v ↦ ValueLE D F (s F v) (t F v) := by
  have h : IsRingFormula (α := Bool) fun F _ v ↦ ValueLE D F (v true) (v false) :=
    .ex ((hD.comp (.var _)).and (.eq (.mul (.var _) (.var _)) (.var _)))
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨s', hs⟩ := hs
  obtain ⟨t', ht⟩ := ht
  refine ⟨BoundedFormula.subst φ fun b ↦ bif b then s' else t', fun F _ v ↦ ?_⟩
  rw [Formula.Realize, BoundedFormula.realize_subst]
  exact (hφ F _).trans (by simp [hs, ht])

theorem IsRingPredicate.valueEq (hD : IsRingPredicate D) (hs : IsRingTerm s)
    (ht : IsRingTerm t) : IsRingFormula fun F _ v ↦ ValueEq D F (s F v) (t F v) :=
  (hD.valueLE hs ht).and (hD.valueLE ht hs)

theorem IsRingPredicate.valueLTOne (hD : IsRingPredicate D) (hs : IsRingTerm s) :
    IsRingFormula fun F _ v ↦ ValueLTOne D F (s F v) :=
  (hD.valueLE .one hs).not

end Formulas

section ValuationRing

/-- `D` defines a valuation ring in `F`. -/
def DefinesValuationRing (D : ∀ (F : Type) [Field F], F → Prop) (F : Type) [Field F] : Prop :=
  (D F 0 ∧ D F 1) ∧ (∀ x : F, D F x → D F (-x)) ∧
    (∀ x y : F, D F x → D F y → D F (x + y) ∧ D F (x * y)) ∧
      ∀ x : F, D F x ∨ ∃ y : F, x * y = 1 ∧ D F y

theorem definesValuationRing_iff (F : Type) [Field F] :
    DefinesValuationRing D F ↔ ∃ W : ValuationSubring F, ∀ x, x ∈ W ↔ D F x := by
  constructor
  · rintro ⟨⟨h0, h1⟩, hneg, hop, hinv⟩
    refine ⟨{ carrier := {x | D F x}
              mul_mem' := fun ha hb ↦ (hop _ _ ha hb).2
              one_mem' := h1
              add_mem' := fun ha hb ↦ (hop _ _ ha hb).1
              zero_mem' := h0
              neg_mem' := fun ha ↦ hneg _ ha
              mem_or_inv_mem' := fun x ↦ (hinv x).imp id ?_ }, fun x ↦ Iff.rfl⟩
    rintro ⟨y, hxy, hy⟩
    rwa [← eq_inv_of_mul_eq_one_right hxy]
  · rintro ⟨W, hW⟩
    simp only [DefinesValuationRing, ← hW]
    refine ⟨⟨W.zero_mem, W.one_mem⟩, fun x ↦ W.neg_mem x,
      fun x y hx hy ↦ ⟨W.add_mem _ _ hx hy, W.mul_mem _ _ hx hy⟩, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · exact .inl W.zero_mem
    · exact (W.mem_or_inv_mem x).imp id fun h ↦ ⟨x⁻¹, mul_inv_cancel₀ hx, h⟩

/-- If a formula defines a valuation ring in `K`, it defines one in every field elementarily
equivalent to `K`. -/
theorem exists_valuationSubring_of_isRingPredicate (hD : IsRingPredicate D) {A K : Type}
    [Field A] [Field K] (hA : A ≅[Language.ring] K) {V : ValuationSubring K}
    (hV : ∀ x, x ∈ V ↔ D K x) : ∃ W : ValuationSubring A, ∀ x, x ∈ W ↔ D A x := by
  have h : IsRingFormula (α := Empty) fun F _ _ ↦ DefinesValuationRing D F :=
    .and (.and (hD.comp .zero) (hD.comp .one)) <|
      .and (.all (.imp (hD.comp (.var _)) (hD.comp (.neg (.var _))))) <|
      .and (.all (.all (.imp (hD.comp (.var _)) (.imp (hD.comp (.var _))
        (.and (hD.comp (.add (.var _) (.var _))) (hD.comp (.mul (.var _) (.var _)))))))) <|
      .all (.or (hD.comp (.var _)) (.ex (.and (.eq (.mul (.var _) (.var _)) .one)
        (hD.comp (.var _)))))
  exact (definesValuationRing_iff A).mp
    ((h.transfer hA).mpr ((definesValuationRing_iff K).mpr ⟨V, hV⟩))

end ValuationRing

/-- Characteristic zero transfers along elementary equivalences of fields. -/
theorem charZero_of_elementarilyEquivalent {A K : Type} [Field A] [Field K] [CharZero K]
    (hA : A ≅[Language.ring] K) : CharZero A := by
  refine charZero_of_inj_zero fun m hm ↦ ?_
  have h : IsRingFormula (α := Empty) fun F _ _ ↦ (m : F) = 0 := .eq (.natCast m) .zero
  exact_mod_cast (h.transfer hA).mp hm

section Henselian

/-- The monic polynomial of degree `d` with lower coefficients `c`. -/
noncomputable def monicOfCoeffs {R : Type*} [CommRing R] (d : ℕ) (c : Fin d → R) : R[X] :=
  X ^ d + ∑ i, C (c i) * X ^ (i : ℕ)

theorem monic_monicOfCoeffs {R : Type*} [CommRing R] (d : ℕ) (c : Fin d → R) :
    (monicOfCoeffs d c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt c)

theorem eq_monicOfCoeffs {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic) :
    f = monicOfCoeffs f.natDegree fun i ↦ f.coeff i := by
  rw [monicOfCoeffs, Fin.sum_univ_eq_sum_range (fun i ↦ C (f.coeff i) * X ^ i)]
  exact hf.as_sum

theorem eval_monicOfCoeffs {R : Type*} [CommRing R] (d : ℕ) (c : Fin d → R) (a : R) :
    (monicOfCoeffs d c).eval a = a ^ d + ∑ i, c i * a ^ (i : ℕ) := by
  simp [monicOfCoeffs, eval_finsetSum]

theorem eval_derivative_monicOfCoeffs {R : Type*} [CommRing R] (d : ℕ) (c : Fin d → R) (a : R) :
    (derivative (monicOfCoeffs d c)).eval a =
      d * a ^ (d - 1) + ∑ i, c i * ((i : ℕ) * a ^ ((i : ℕ) - 1)) := by
  simp [monicOfCoeffs, eval_finsetSum, derivative_X_pow]

/-- Hensel's lemma for monic polynomials of degree `d` over the valuation ring defined by `D`. -/
def HenselDegree (D : ∀ (F : Type) [Field F], F → Prop) (d : ℕ) (F : Type) [Field F] : Prop :=
  ∀ c : Fin d → F, (∀ i, D F (c i)) → ∀ a : F, D F a →
    ValueLTOne D F (a ^ d + ∑ i, c i * a ^ (i : ℕ)) →
    ¬ ValueLTOne D F (d * a ^ (d - 1) + ∑ i, c i * ((i : ℕ) * a ^ ((i : ℕ) - 1))) →
    ∃ b : F, b ^ d + ∑ i, c i * b ^ (i : ℕ) = 0 ∧ ValueLTOne D F (b - a)

theorem henselianLocalRing_iff {F : Type} [Field F] {W : ValuationSubring F}
    (hW : ∀ x, x ∈ W ↔ D F x) : HenselianLocalRing W ↔ ∀ d, HenselDegree D d F := by
  constructor
  · intro _ d c hc a ha h1 h2
    let c' : Fin d → W := fun i ↦ ⟨c i, (hW _).mpr (hc i)⟩
    let a' : W := ⟨a, (hW _).mpr ha⟩
    rw [valueLTOne_iff hW] at h1 h2
    obtain ⟨b, hb, hba⟩ := HenselianLocalRing.is_henselian (monicOfCoeffs d c')
      (monic_monicOfCoeffs d c') a'
      (by rw [ValuationSubring.valuation_lt_one_iff, eval_monicOfCoeffs]; simpa [c', a'] using h1)
      (by
        rw [← IsLocalRing.notMem_maximalIdeal, ValuationSubring.valuation_lt_one_iff,
          eval_derivative_monicOfCoeffs]
        simpa [c', a'] using h2)
    refine ⟨b, ?_, ?_⟩
    · rw [IsRoot.def, eval_monicOfCoeffs] at hb
      simpa [c'] using congrArg (Subtype.val : W → F) hb
    · rw [valueLTOne_iff hW]
      simpa [a'] using (ValuationSubring.valuation_lt_one_iff W _).mp hba
  · intro h
    refine ⟨fun f hf a h1 h2 ↦ ?_⟩
    rw [← IsLocalRing.notMem_maximalIdeal, ValuationSubring.valuation_lt_one_iff,
      eq_monicOfCoeffs hf, eval_derivative_monicOfCoeffs] at h2
    rw [ValuationSubring.valuation_lt_one_iff, eq_monicOfCoeffs hf, eval_monicOfCoeffs] at h1
    obtain ⟨b, hb, hba⟩ := h f.natDegree (fun i ↦ f.coeff i) (fun i ↦ (hW _).mp (f.coeff i).2)
      a ((hW _).mp a.2) (by rw [valueLTOne_iff hW]; simpa using h1)
      (by rw [valueLTOne_iff hW]; simpa using h2)
    rw [valueLTOne_iff hW] at hba
    have hbW : b ∈ W := by
      have := W.add_mem _ _ ((W.valuation_le_one_iff _).mp hba.le) a.2
      simpa using this
    refine ⟨⟨b, hbW⟩, ?_, ?_⟩
    · rw [IsRoot.def, eq_monicOfCoeffs hf, eval_monicOfCoeffs]
      exact Subtype.ext (by simpa using hb)
    · rw [ValuationSubring.valuation_lt_one_iff]
      simpa using hba

/-- Henselianity of a definable valuation ring transfers along elementary equivalences. -/
theorem henselianLocalRing_of_elementarilyEquivalent (hD : IsRingPredicate D) {A K : Type}
    [Field A] [Field K] (hA : A ≅[Language.ring] K) {V : ValuationSubring K}
    {W : ValuationSubring A} (hV : ∀ x, x ∈ V ↔ D K x) (hW : ∀ x, x ∈ W ↔ D A x)
    [HenselianLocalRing V] : HenselianLocalRing W := by
  refine (henselianLocalRing_iff hW).mpr fun d ↦ ?_
  have h : IsRingFormula (α := Empty) fun F _ _ ↦ HenselDegree D d F :=
    .forall_tuple <| .imp (.forall_finite fun i ↦ hD.comp (.var _)) <| .all <|
      .imp (hD.comp (.var _)) <|
      .imp (hD.valueLTOne (.add (.pow (.var _) _)
        (.sum _ fun i ↦ .mul (.var _) (.pow (.var _) _)))) <|
      .imp (.not (hD.valueLTOne (.add (.mul (.natCast _) (.pow (.var _) _))
        (.sum _ fun i ↦ .mul (.var _) (.mul (.natCast _) (.pow (.var _) _)))))) <|
      .ex <| .and (.eq (.add (.pow (.var _) _)
        (.sum _ fun i ↦ .mul (.var _) (.pow (.var _) _))) .zero)
        (hD.valueLTOne (.sub (.var _) (.var _)))
  exact (h.transfer hA).mpr ((henselianLocalRing_iff hV).mp ‹_› d)

end Henselian

/-- `|p| < 1` transfers along elementary equivalences. -/
theorem valuation_natCast_lt_one_of_elementarilyEquivalent (hD : IsRingPredicate D) {A K : Type}
    [Field A] [Field K] (hA : A ≅[Language.ring] K) {V : ValuationSubring K}
    {W : ValuationSubring A} (hV : ∀ x, x ∈ V ↔ D K x) (hW : ∀ x, x ∈ W ↔ D A x) {p : ℕ}
    (hp : V.valuation (p : K) < 1) : W.valuation (p : A) < 1 := by
  have h : IsRingFormula (α := Empty) fun F _ _ ↦ ValueLTOne D F p := hD.valueLTOne (.natCast p)
  rw [← valueLTOne_iff hV] at hp
  exact (valueLTOne_iff hW _).mp ((h.transfer hA).mpr hp)

section Ramification

/-- There are exactly `e` values in `[|p|, 1)`. -/
def HasRamification (D : ∀ (F : Type) [Field F], F → Prop) (p e : ℕ) (F : Type) [Field F] :
    Prop :=
  ∃ x : Fin e → F, (∀ i, ValueLE D F p (x i) ∧ ValueLTOne D F (x i)) ∧
    (∀ i j, ValueEq D F (x i) (x j) → i = j) ∧
    ∀ y : F, ValueLE D F p y → ValueLTOne D F y → ∃ i, ValueEq D F (x i) y

theorem hasRamification_iff {F : Type} [Field F] {W : ValuationSubring F}
    (hW : ∀ x, x ∈ W ↔ D F x) (p e : ℕ) : HasRamification D p e F ↔
      {γ : W.ValueGroup | W.valuation (p : F) ≤ γ ∧ γ < 1}.Finite ∧
      Nat.card {γ : W.ValueGroup | W.valuation (p : F) ≤ γ ∧ γ < 1} = e := by
  simp only [HasRamification, valueLE_iff hW, valueEq_iff hW, valueLTOne_iff hW]
  constructor
  · rintro ⟨x, hx, hinj, hsurj⟩
    let g : Fin e → {γ : W.ValueGroup | W.valuation (p : F) ≤ γ ∧ γ < 1} :=
      fun i ↦ ⟨W.valuation (x i), hx i⟩
    have hg : Function.Bijective g := by
      refine ⟨fun i j hij ↦ hinj i j (congrArg Subtype.val hij), ?_⟩
      rintro ⟨γ, h1, h2⟩
      obtain ⟨y, rfl⟩ := W.valuation_surjective γ
      obtain ⟨i, hi⟩ := hsurj y h1 h2
      exact ⟨i, Subtype.ext hi⟩
    exact ⟨Set.finite_coe_iff.mp (Finite.of_surjective g hg.2),
      by rw [← Nat.card_eq_of_bijective g hg, Nat.card_fin]⟩
  · rintro ⟨hfin, hcard⟩
    have := hfin.to_subtype
    let g := (Finite.equivFinOfCardEq hcard).symm
    choose x hx using fun i ↦ W.valuation_surjective (g i).1
    refine ⟨x, fun i ↦ ?_, fun i j hij ↦ ?_, fun y h1 h2 ↦ ?_⟩
    · rw [hx]
      exact (g i).2
    · rw [hx, hx] at hij
      exact g.injective (Subtype.ext hij)
    · obtain ⟨i, hi⟩ := g.surjective ⟨_, h1, h2⟩
      exact ⟨i, by rw [hx, hi]⟩

/-- Finite ramification and the ramification index transfer along elementary equivalences. -/
theorem finite_and_natCard_of_elementarilyEquivalent (hD : IsRingPredicate D) {A K : Type}
    [Field A] [Field K] (hA : A ≅[Language.ring] K) {V : ValuationSubring K}
    {W : ValuationSubring A} (hV : ∀ x, x ∈ V ↔ D K x) (hW : ∀ x, x ∈ W ↔ D A x) (p : ℕ)
    (hram : {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1}.Finite) :
    {γ : W.ValueGroup | W.valuation (p : A) ≤ γ ∧ γ < 1}.Finite ∧
      Nat.card {γ : W.ValueGroup | W.valuation (p : A) ≤ γ ∧ γ < 1} =
        Nat.card {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1} := by
  have h (e : ℕ) : IsRingFormula (α := Empty) fun F _ _ ↦ HasRamification D p e F :=
    .exists_tuple <| .and (.forall_finite fun i ↦
        .and (hD.valueLE (.natCast p) (.var _)) (hD.valueLTOne (.var _))) <|
      .and (.forall_finite fun i ↦ .forall_finite fun j ↦
        .imp (hD.valueEq (.var _) (.var _)) (.const _)) <|
      .all <| .imp (hD.valueLE (.natCast p) (.var _)) <| .imp (hD.valueLTOne (.var _)) <|
      .exists_finite fun i ↦ hD.valueEq (.var _) (.var _)
  exact (hasRamification_iff hW p _).mp
    (((h _).transfer hA).mpr ((hasRamification_iff hV p _).mpr ⟨hram, rfl⟩))

end Ramification

section Presburger

/-- The Presburger axiom for `m`: there is a least value `|ϖ| > 1`, and every value is
`|ϖ ^ k * y ^ m|` for some `k < m`. -/
def PresburgerDegree (D : ∀ (F : Type) [Field F], F → Prop) (m : ℕ) (F : Type) [Field F] :
    Prop :=
  ∃ ϖ : F, ¬ ValueLE D F ϖ 1 ∧ (∀ x : F, ¬ ValueLE D F x 1 → ValueLE D F ϖ x) ∧
    ∀ x : F, x ≠ 0 → ∃ k : Fin m, ∃ y : F, ValueEq D F x (ϖ ^ (k : ℕ) * y ^ m)

theorem presburger_iff {F : Type} [Field F] {W : ValuationSubring F}
    (hW : ∀ x, x ∈ W ↔ D F x) : (∀ m, 0 < m → PresburgerDegree D m F) ↔
      ∃ ϖ : W.ValueGroupˣ, 1 < ϖ ∧ (∀ γ : W.ValueGroupˣ, 1 < γ → ϖ ≤ γ) ∧
        ∀ m : ℕ, 0 < m → ∀ γ : W.ValueGroupˣ, ∃ k < m, ∃ δ : W.ValueGroupˣ,
          γ = ϖ ^ k * δ ^ m := by
  simp only [PresburgerDegree, valueLE_iff hW, valueEq_iff hW, map_one, not_le, map_mul, map_pow]
  constructor
  · intro h
    obtain ⟨ϖ, h1, hmin, -⟩ := h 1 one_pos
    have h0 : W.valuation ϖ ≠ 0 := (zero_lt_one.trans h1).ne'
    refine ⟨Units.mk0 _ h0, h1, fun γ hγ ↦ ?_, fun m hm γ ↦ ?_⟩
    · obtain ⟨x, hx⟩ := W.valuation_surjective γ
      have := hmin x (by rw [hx]; exact hγ)
      rw [hx] at this
      exact this
    · obtain ⟨ϖ', h1', hmin', hdiv⟩ := h m hm
      have heq : W.valuation ϖ' = W.valuation ϖ := le_antisymm (hmin' _ h1) (hmin _ h1')
      obtain ⟨x, hx⟩ := W.valuation_surjective γ
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact γ.ne_zero (by rw [← hx, map_zero])
      obtain ⟨k, y, hy⟩ := hdiv x hx0
      rw [hx, heq] at hy
      have hy0 : W.valuation y ≠ 0 := by
        intro hy0
        rw [hy0, zero_pow hm.ne', mul_zero] at hy
        exact γ.ne_zero hy
      exact ⟨k, k.2, Units.mk0 _ hy0, Units.ext (by simpa using hy)⟩
  · rintro ⟨ϖ, h1, hmin, hdiv⟩ m hm
    obtain ⟨w, hw⟩ := W.valuation_surjective ϖ
    refine ⟨w, by rw [hw]; exact h1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hw]
      exact hmin (Units.mk0 _ (zero_lt_one.trans hx).ne') hx
    · obtain ⟨k, hk, δ, hδ⟩ := hdiv m hm (Units.mk0 _ ((map_ne_zero W.valuation).mpr hx))
      obtain ⟨y, hy⟩ := W.valuation_surjective δ
      refine ⟨⟨k, hk⟩, y, ?_⟩
      rw [hw, hy]
      simpa using congrArg Units.val hδ

/-- The Presburger axioms for the value group transfer along elementary equivalences. -/
theorem presburger_of_elementarilyEquivalent (hD : IsRingPredicate D) {A K : Type}
    [Field A] [Field K] (hA : A ≅[Language.ring] K) {V : ValuationSubring K}
    {W : ValuationSubring A} (hV : ∀ x, x ∈ V ↔ D K x) (hW : ∀ x, x ∈ W ↔ D A x)
    (hZ : ∃ ϖ : V.ValueGroupˣ, 1 < ϖ ∧ (∀ γ : V.ValueGroupˣ, 1 < γ → ϖ ≤ γ) ∧
      ∀ m : ℕ, 0 < m → ∀ γ : V.ValueGroupˣ, ∃ k < m, ∃ δ : V.ValueGroupˣ, γ = ϖ ^ k * δ ^ m) :
    ∃ ϖ : W.ValueGroupˣ, 1 < ϖ ∧ (∀ γ : W.ValueGroupˣ, 1 < γ → ϖ ≤ γ) ∧
      ∀ m : ℕ, 0 < m → ∀ γ : W.ValueGroupˣ, ∃ k < m, ∃ δ : W.ValueGroupˣ,
        γ = ϖ ^ k * δ ^ m := by
  refine (presburger_iff hW).mp fun m hm ↦ ?_
  have h : IsRingFormula (α := Empty) fun F _ _ ↦ PresburgerDegree D m F :=
    .ex <| .and (.not (hD.valueLE (.var _) .one)) <|
      .and (.all (.imp (.not (hD.valueLE (.var _) .one)) (hD.valueLE (.var _) (.var _)))) <|
      .all <| .imp (.not (.eq (.var _) .zero)) <| .exists_finite fun k ↦ .ex <|
      hD.valueEq (.var _) (.mul (.pow (.var _) _) (.pow (.var _) _))
  exact (h.transfer hA).mpr ((presburger_iff hV).mpr hZ m hm)

end Presburger

section ResidueField

/-- The residue field of a definable valuation ring is interpreted in the field: every formula
about residues is translated into a formula about representatives, the same for all fields.
Equality of residues becomes `|x - y| < 1`, and quantifiers are restricted to the valuation
ring. -/
theorem exists_isRingFormula_residue (hD : IsRingPredicate D) {m : ℕ}
    (φ : Language.ring.BoundedFormula α m) :
    ∃ P : ∀ (F : Type) [Field F], (α ⊕ Fin m → F) → Prop, IsRingFormula P ∧
      ∀ (F : Type) [Field F] (W : ValuationSubring F), (∀ x, x ∈ W ↔ D F x) →
        ∀ v : α ⊕ Fin m → W, P F (fun a ↦ v a) ↔
          φ.Realize (fun a ↦ IsLocalRing.residue W (v (.inl a)))
            fun i ↦ IsLocalRing.residue W (v (.inr i)) := by
  induction φ with
  | falsum => exact ⟨fun _ _ _ ↦ False, .const False, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | rel R => exact isEmptyElim R
  | equal t₁ t₂ =>
    refine ⟨fun F _ v ↦ ValueLTOne D F (t₁.realize v - t₂.realize v),
      hD.valueLTOne (.sub ⟨t₁, fun _ _ _ ↦ rfl⟩ ⟨t₂, fun _ _ _ ↦ rfl⟩), fun F _ W hW v ↦ ?_⟩
    have hres : (Sum.elim (fun a ↦ IsLocalRing.residue W (v (.inl a)))
        fun i ↦ IsLocalRing.residue W (v (.inr i))) = fun a ↦ IsLocalRing.residue W (v a) := by
      funext a
      cases a <;> rfl
    refine (valueLTOne_iff hW _).trans ?_
    change _ ↔ t₁.realize (Sum.elim _ _) = t₂.realize (Sum.elim _ _)
    rw [hres, realize_term_ringHom, realize_term_ringHom, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    have hc (t) := realize_term_ringHom W.subtype t v
    simp only [ValuationSubring.subtype_apply] at hc
    rw [hc, hc]
    rfl
  | imp φ ψ hφ hψ =>
    obtain ⟨P, hP, hP'⟩ := hφ
    obtain ⟨Q, hQ, hQ'⟩ := hψ
    exact ⟨_, hP.imp hQ, fun F _ W hW v ↦ imp_congr (hP' F W hW v) (hQ' F W hW v)⟩
  | @all m φ hφ =>
    obtain ⟨P, hP, hP'⟩ := hφ
    let g : α ⊕ Fin (m + 1) → (α ⊕ Fin m) ⊕ Unit :=
      Sum.elim (fun a ↦ .inl (.inl a)) (Fin.snoc (fun i ↦ .inl (.inr i)) (.inr ()))
    refine ⟨fun F _ v ↦ ∀ x : F, D F x → P F fun a ↦ Sum.elim v (fun _ ↦ x) (g a), ?_, ?_⟩
    · refine .all (.imp (hD.comp (.var _)) ((hP.relabel g).congr fun F _ v ↦ ?_))
      refine iff_of_eq (congrArg (P F) (funext fun a ↦ ?_))
      rcases g a with b | b <;> rfl
    · intro F _ W hW v
      have key (x : W) : P F (fun a ↦ Sum.elim (fun a ↦ (v a : F)) (fun _ ↦ (x : F)) (g a)) ↔
          φ.Realize (fun a ↦ IsLocalRing.residue W (v (.inl a)))
            (Fin.snoc (fun i ↦ IsLocalRing.residue W (v (.inr i)))
              (IsLocalRing.residue W x)) := by
        convert hP' F W hW (fun a ↦ Sum.elim v (fun _ ↦ x) (g a)) using 2
        · funext a
          rcases g a with b | b <;> rfl
        · rfl
        · funext i
          refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [g]
      constructor
      · intro H y
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
        exact (key x).mp (H x ((hW _).mp x.2))
      · exact fun H x hx ↦ (key ⟨x, (hW _).mpr hx⟩).mpr (H _)

/-- The residue fields of valuation rings defined by the same formula in elementarily equivalent
fields are elementarily equivalent. -/
theorem residueField_elementarilyEquivalent (hD : IsRingPredicate D) {A K : Type}
    [Field A] [Field K] (hA : A ≅[Language.ring] K) {V : ValuationSubring K}
    {W : ValuationSubring A} (hV : ∀ x, x ∈ V ↔ D K x) (hW : ∀ x, x ∈ W ↔ D A x) :
    IsLocalRing.ResidueField W ≅[Language.ring] IsLocalRing.ResidueField V := by
  refine elementarilyEquivalent_iff.mpr fun φ ↦ ?_
  obtain ⟨P, hP, hP'⟩ := exists_isRingFormula_residue hD φ
  let u (F : Type) : Empty ⊕ Fin 0 → F := fun a ↦ isEmptyElim a
  have h : IsRingFormula (α := Empty) fun F _ _ ↦ P F (u F) :=
    (hP.relabel (fun a ↦ isEmptyElim a : Empty ⊕ Fin 0 → Empty)).congr fun F _ v ↦
      iff_of_eq (congrArg (P F) (Subsingleton.elim _ _))
  have key {F : Type} [Field F] (U : ValuationSubring F) (hU : ∀ x, x ∈ U ↔ D F x) :
      P F (u F) ↔ IsLocalRing.ResidueField U ⊨ φ := by
    refine Iff.trans (iff_of_eq (congrArg (P F) (Subsingleton.elim _ _)))
      ((hP' F U hU (u U)).trans (iff_of_eq ?_))
    exact congrArg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact (key W hW).symm.trans ((h.transfer hA).trans (key V hV))

end ResidueField

end SectionConjecture.Standard
