import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Curves.Pi1
import SectionConjecture.Curves.DivisorClasses
import SectionConjecture.PartI.ConstantExtension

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

open scoped TensorProduct

/-- Adjoining the image of a curve function field to an algebraic extension of its
constants realizes the constant extension inside the chosen ambient field. -/
theorem isCurve_adjoin_of_algebraic_constants {K E C T : Type}
    [Field K] [CharZero K] [Field E] [Algebra K E] [Field C] [Algebra K C]
    [Algebra.IsAlgebraic K C] [Field T] [Algebra K T] [Algebra C T] [IsScalarTower K C T]
    (hE : IsCurveFunctionField K E) (f : E →ₐ[K] T) :
    IsCurveFunctionField C (IntermediateField.adjoin C (Set.range f)) := by
  let B := IntermediateField.adjoin C (Set.range f)
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap K C).injective
  have : IsDomain (C ⊗[K] E) := ConstantExtension.tensor_domain C hE
  have : IsScalarTower K C B := IsScalarTower.of_algebraMap_eq fun a ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K C T a)
  let j : E →ₐ[K] B := f.codRestrict (B.toSubalgebra.restrictScalars K) fun x ↦
    IntermediateField.subset_adjoin C _ ⟨x, rfl⟩
  let μ : C ⊗[K] E →ₐ[C] B :=
    Algebra.TensorProduct.lift (Algebra.ofId C B) j (fun _ _ ↦ mul_comm _ _)
  have hμ_app (x : E) : μ ((1 : C) ⊗ₜ[K] x) = j x := by
    calc
      _ = Algebra.ofId C B 1 * j x :=
        Algebra.TensorProduct.lift_tmul (Algebra.ofId C B) j (fun _ _ ↦ mul_comm _ _) 1 x
      _ = _ := by rw [map_one, one_mul]
  let : Field (C ⊗[K] E) := (Algebra.TensorProduct.isField_of_isAlgebraic K C E
    (Or.inl (inferInstance : Algebra.IsAlgebraic K C))).toField
  have hB : B ≤ (B.val.comp μ).fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x, rfl⟩
    refine ⟨1 ⊗ₜ[K] x, ?_⟩
    change (μ (1 ⊗ₜ[K] x) : T) = f x
    exact congrArg Subtype.val (hμ_app x)
  have hμ : Function.Surjective μ := fun x ↦ by
    obtain ⟨z, hz⟩ := hB x.property
    exact ⟨z, Subtype.ext hz⟩
  let : Algebra (C ⊗[K] E) B := μ.toAlgebra
  have : IsScalarTower C (C ⊗[K] E) B :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (μ.commutes x).symm
  have : IsFractionRing (C ⊗[K] E) B := IsFractionRing.of_algEquiv
    (AlgEquiv.ofBijective (Algebra.ofId (C ⊗[K] E) B) ⟨μ.injective, hμ⟩)
  exact ConstantExtension.curve hE B

/-- The geometric cover field of Corollary 9.4 (`cor:full`) is a curve function field
over the algebraically closed constants. -/
theorem isCurve_geometric_cover_adjoin {K F : Type} [Field K] [Field F] [Algebra K F]
    [CharZero K] (E : IntermediateField F (Ω F)) (hE : IsCurveFunctionField K E) :
    IsCurveFunctionField (Kbar K F) (IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))) := by
  have : IsScalarTower K E (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f := IsScalarTower.toAlgHom K E (Ω F)
  have hf : Set.range f = (E : Set (Ω F)) := by
    ext x
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [← hf]
  exact isCurve_adjoin_of_algebraic_constants hE f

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
