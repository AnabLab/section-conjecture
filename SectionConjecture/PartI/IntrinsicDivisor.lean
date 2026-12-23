import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Curves.Pi1
import SectionConjecture.Curves.DivisorClasses

/-!
# Divisibility of geometric principal divisors

For the division cover in §6 (`sec:solv`), prolong each geometric place
to the algebraic closure. Compare the given value with an attained power
there and descend the quotient as a unit at the original place.
-/

namespace SectionConjecture

open _root_.ValuationSubring

variable {K F : Type} [Field K] [Field F] [Algebra K F]

private theorem geometric_adjoin_toSubfield (E : IntermediateField F (Ω F)) :
    (IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))).toSubfield =
      E.toSubfield ⊔ (Kbar K F).toSubfield := by
  have hK : Set.range (algebraMap (Kbar K F) (Ω F)) =
      ((Kbar K F).toSubfield : Set (Ω F)) := by
    ext x
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [IntermediateField.adjoin_toSubfield, hK, Subfield.closure_union,
    Subfield.closure_eq]
  change (Kbar K F).toSubfield ⊔ Subfield.closure (E.toSubfield : Set (Ω F)) = _
  rw [Subfield.closure_eq, sup_comm]

/-- The two scalar structures on the geometric cover field in Corollary 9.4 (`cor:full`)
have the same underlying subfield of the algebraic closure. -/
theorem geometric_cover_adjoin_toSubfield_eq (E : IntermediateField F (Ω F)) :
    (IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))).toSubfield =
      (E ⊔ IntermediateField.adjoin F (Kbar K F : Set (Ω F))).toSubfield := by
  rw [geometric_adjoin_toSubfield, IntermediateField.sup_toSubfield,
    IntermediateField.adjoin_toSubfield, Subfield.closure_union]
  change _ = E.toSubfield ⊔ (Subfield.closure (Set.range (algebraMap F (Ω F))) ⊔
    Subfield.closure ((Kbar K F).toSubfield : Set (Ω F)))
  have hle : Subfield.closure (Set.range (algebraMap F (Ω F))) ≤ E.toSubfield :=
    Subfield.closure_le.mpr E.set_range_subset
  rw [Subfield.closure_eq, ← sup_assoc, sup_eq_left.mpr hle]

/-- The geometric cover field of Corollary 9.4 (`cor:full`) is a curve function field
over the algebraically closed constants. -/
theorem isCurve_geometric_cover_adjoin (E : IntermediateField F (Ω F))
    (hE : IsCurveFunctionField K E) :
    IsCurveFunctionField (Kbar K F) (IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))) := by
  let B := IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))
  let : IsScalarTower K E (Ω F) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply K F (Ω F), IsScalarTower.algebraMap_apply K F E]
    rfl
  let j : E →+* B := E.val.toRingHom.codRestrict B.toSubfield fun x =>
    IntermediateField.subset_adjoin (Kbar K F) (E : Set (Ω F)) x.property
  let : Algebra E B := j.toAlgebra
  let : IsScalarTower E B (Ω F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra.IsAlgebraic B (Ω F) := Algebra.IsAlgebraic.tower_top (K := E) B
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hE.fg
    let f := IsScalarTower.toAlgHom K E (Ω F)
    have hsΩ : IntermediateField.adjoin K (f '' (s : Set E)) = E.restrictScalars K := by
      rw [← IntermediateField.adjoin_map, hs, ← AlgHom.fieldRange_eq_map]
      apply IntermediateField.toSubfield_injective
      rw [AlgHom.fieldRange_toSubfield, IntermediateField.restrictScalars_toSubfield]
      exact congrArg IntermediateField.toSubfield E.fieldRange_val
    have hadjoin : IntermediateField.adjoin (Kbar K F) (f '' (s : Set E)) = B := by
      apply IntermediateField.toSubfield_injective
      change ((IntermediateField.adjoin (Kbar K F) (f '' (s : Set E))).restrictScalars K).toSubfield =
        B.toSubfield
      rw [IntermediateField.restrictScalars_adjoin_eq_sup, hsΩ, IntermediateField.sup_toSubfield,
        IntermediateField.restrictScalars_toSubfield, geometric_adjoin_toSubfield]
      exact sup_comm _ _
    have hfg : B.FG := hadjoin ▸ IntermediateField.fg_adjoin_of_finite (s.finite_toSet.image f)
    exact IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hfg)
  · let : FaithfulSMul (Kbar K F) B :=
      (faithfulSMul_iff_algebraMap_injective (Kbar K F) B).mpr (algebraMap (Kbar K F) B).injective
    let : FaithfulSMul B (Ω F) :=
      (faithfulSMul_iff_algebraMap_injective B (Ω F)).mpr B.val.injective
    calc
      Algebra.trdeg (Kbar K F) B = Algebra.trdeg (Kbar K F) (Ω F) := by
        simpa only [trdeg_eq_zero (R := B) (A := Ω F), add_zero] using
          trdeg_add_eq (Kbar K F) B (A := Ω F)
      _ = Algebra.trdeg K (Ω F) := by
        simpa only [trdeg_eq_zero (R := K) (A := Kbar K F), zero_add] using
          trdeg_add_eq K (Kbar K F) (A := Ω F)
      _ = 1 := by
        simpa only [hE.trdeg_eq_one, trdeg_eq_zero (R := E) (A := Ω F), add_zero] using
          (trdeg_add_eq K E (A := Ω F)).symm
  · let : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
    intro x hx
    exact hx.isIntegral.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)

/-- If the values of a function on all prolongations are powers of values attained in
the geometric cover field, then the order at every place of that field is divisible
by the same exponent. This is the order comparison for draft Lemma 9.3 (`lem:fibre`). -/
theorem dvd_ord_of_ambient_geometric_value [CharZero K]
    (hF : IsCurveFunctionField K F) (E : IntermediateField F (Ω F)) {n : ℕ} (hn : 0 < n) :
    let B := IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))
    ∀ (_ : IsCurveFunctionField (Kbar K F) B) (c : Bˣ),
      (∀ (P : Place K F) (W : ValuationSubring (Ω F)), LiesOver K F W P →
        ∃ y ∈ E ⊔ IntermediateField.adjoin F (Kbar K F : Set (Ω F)),
          W.valuation (algebraMap B (Ω F) (c : B)) = W.valuation y ^ n) →
      ∀ P : Place (Kbar K F) B, (n : ℤ) ∣ P.ord (c : B) := by
  intro B hB c hP P
  let : WeilCurves.FunctionField.IsFunctionField (Kbar K F) B := hB.isFunctionField
  let : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
  obtain ⟨W, hW⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension
    (algebraMap B (Ω F)) P.valuationSubring
  have hWproper : W ≠ ⊤ := by
    intro hw
    apply P.toWC.ne_top
    rw [Place.toWC_val, ← hW, hw]
    ext x
    simp
  have hproper : W.comap (algebraMap F (Ω F)) ≠ ⊤ := by
    intro ht
    apply hWproper
    refine eq_top_iff.mpr fun x _ ↦ ?_
    let f := (algebraMap F (Ω F)).codRestrict W.toSubring fun a ↦
      show a ∈ W.comap (algebraMap F (Ω F)) by rw [ht]; trivial
    have hx := IsIntegral.map_of_comp_eq f (RingHom.id (Ω F)) (RingHom.ext fun _ ↦ rfl)
      (Algebra.IsIntegral.isIntegral (R := F) x)
    exact LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring hx
  have hconst (x : Kbar K F) : algebraMap (Kbar K F) (Ω F) x ∈ W := by
    rw [IsScalarTower.algebraMap_apply (Kbar K F) B (Ω F), ← ValuationSubring.mem_comap, hW,
      P.mem_valuationSubring_iff]
    exact .inr (by rw [P.ord_algebraMap])
  let Q : WeilCurves.FunctionField.Place K F :=
    ⟨W.comap (algebraMap F (Ω F)), hproper, fun a ↦ by
      change algebraMap F (Ω F) (algebraMap K F a) ∈ W
      rw [← IsScalarTower.algebraMap_apply K F (Ω F), IsScalarTower.algebraMap_apply K (Kbar K F)]
      exact hconst (algebraMap K (Kbar K F) a)⟩
  have hQ : LiesOver K F W (Place.ofWC Q) := fun x ↦ Q.mem_iff_ord_nonneg (f := x)
  obtain ⟨y, hy, hv⟩ := hP (Place.ofWC Q) W hQ
  let b : B := ⟨y, by
    change y ∈ B.toSubfield
    rw [geometric_cover_adjoin_toSubfield_eq E]
    exact hy⟩
  have hb : b ≠ 0 := by
    intro h
    have hy0 : y = 0 := congrArg Subtype.val h
    rw [hy0, map_zero, zero_pow hn.ne'] at hv
    exact c.ne_zero ((map_eq_zero (algebraMap B (Ω F))).mp ((map_eq_zero W.valuation).mp hv))
  let z := (c : B) / b ^ n
  have hz0 : z ≠ 0 := div_ne_zero c.ne_zero (pow_ne_zero _ hb)
  have hz : W.valuation (algebraMap B (Ω F) z) = 1 := by
    change W.valuation (algebraMap B (Ω F) ((c : B) / b ^ n)) = 1
    have hv' : W.valuation (algebraMap B (Ω F) (c : B)) =
        W.valuation (algebraMap B (Ω F) b) ^ n := hv
    simp only [map_div₀, map_pow, hv']
    exact div_self (pow_ne_zero _ ((map_ne_zero W.valuation).mpr ((map_ne_zero _).mpr hb)))
  have hle (x : B) : W.valuation (algebraMap B (Ω F) x) ≤ 1 ↔ x ∈ P.valuationSubring := by
    rw [W.valuation_le_one_iff, ← ValuationSubring.mem_comap, hW]
  have hz' : W.valuation (algebraMap B (Ω F) z⁻¹) ≤ 1 := by
    rw [map_inv₀, map_inv₀, hz, inv_one]
  have hnonneg := (P.mem_valuationSubring_iff.mp ((hle z).mp hz.le)).resolve_left hz0
  have hnonpos := (P.mem_valuationSubring_iff.mp ((hle z⁻¹).mp hz')).resolve_left (inv_ne_zero hz0)
  rw [P.ord_inv hz0] at hnonpos
  have hzero : P.ord z = 0 := by omega
  have hpow := P.toWC.ord_pow b n
  rw [Place.ord_toWC, Place.ord_toWC] at hpow
  dsimp only [z] at hzero
  rw [div_eq_mul_inv, P.ord_mul c.ne_zero (inv_ne_zero (pow_ne_zero _ hb)),
    P.ord_inv (pow_ne_zero _ hb), hpow] at hzero
  exact ⟨P.ord b, by omega⟩

namespace Divisor

/-- The principal divisor of a function on a curve over a perfect field, in our
normalized-order convention. -/
noncomputable def principalOfCurve {k L : Type} [Field k] [PerfectField k] [Field L] [Algebra k L]
    (hL : IsCurveFunctionField k L) (x : L) : Divisor k L :=
  let : WeilCurves.FunctionField.IsFunctionField k L := hL.isFunctionField
  Finsupp.equivMapDomain (Place.equivWC k L).symm (WeilCurves.FunctionField.Divisor.div k x)

@[simp]
theorem principalOfCurve_apply {k L : Type} [Field k] [PerfectField k] [Field L] [Algebra k L]
    (hL : IsCurveFunctionField k L) (x : L) (P : Place k L) :
    principalOfCurve hL x P = P.ord x := by
  let : WeilCurves.FunctionField.IsFunctionField k L := hL.isFunctionField
  simp [principalOfCurve]

/-- The divisor of a function has degree zero over a perfect constant field. -/
theorem deg_principalOfCurve {k L : Type} [Field k] [PerfectField k] [Field L] [Algebra k L]
    (hL : IsCurveFunctionField k L) (x : L) : (principalOfCurve hL x).deg = 0 := by
  let : WeilCurves.FunctionField.IsFunctionField k L := hL.isFunctionField
  have he : (principalOfCurve hL x).toWC = WeilCurves.FunctionField.Divisor.div k x := by
    ext Q
    obtain ⟨P, rfl⟩ := (Place.equivWC k L).surjective Q
    rw [Place.equivWC_apply, toWC_apply, principalOfCurve_apply,
      WeilCurves.FunctionField.Divisor.div_apply, Place.ord_toWC]
  rw [← deg_toWC, he, WeilCurves.FunctionField.Divisor.deg_div]

end Divisor

/-- The ambient value condition for the division cover in draft Lemma 9.3 (`lem:fibre`)
gives divisibility of the principal divisor on the geometric curve by a degree-zero divisor. -/
theorem exists_geometric_divisor_of_ambient_value [CharZero K]
    (hF : IsCurveFunctionField K F) (E : IntermediateField F (Ω F)) {n : ℕ} (hn : 0 < n) :
    let B := IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))
    let : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
    ∀ (hB : IsCurveFunctionField (Kbar K F) B) (c : Bˣ),
      (∀ (P : Place K F) (W : ValuationSubring (Ω F)), LiesOver K F W P →
        ∃ y ∈ E ⊔ IntermediateField.adjoin F (Kbar K F : Set (Ω F)),
          W.valuation (algebraMap B (Ω F) (c : B)) = W.valuation y ^ n) →
      ∃ D : Divisor.degZero (Kbar K F) B, Divisor.principalOfCurve hB (c : B) = n • D.val := by
  intro B _ hB c hP
  let A := Divisor.principalOfCurve hB (c : B)
  let D := A.mapRange (fun z : ℤ => z / n) (Int.zero_ediv _)
  have he : A = n • D := by
    apply Finsupp.ext
    intro P
    change A P = (n • D) P
    rw [Finsupp.smul_apply, nsmul_eq_mul]
    change A P = (n : ℤ) * (A P / n)
    have hd : (n : ℤ) ∣ A P := by
      dsimp only [A]
      rw [Divisor.principalOfCurve_apply]
      exact dvd_ord_of_ambient_geometric_value hF E hn hB c hP P
    rw [Int.mul_ediv_cancel' hd]
  have hzero : A.deg = 0 := Divisor.deg_principalOfCurve hB (c : B)
  have hdeg := congrArg (Divisor.degHom (Kbar K F) B) he
  rw [map_nsmul, Divisor.degHom_apply, Divisor.degHom_apply, hzero, nsmul_eq_mul] at hdeg
  have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact ⟨⟨D, (mul_eq_zero.mp hdeg.symm).resolve_left hn0⟩, he⟩

end SectionConjecture
