import SectionConjecture.Phase2.BranchPlaces
import SectionConjecture.PartI.FreeCover
import SectionConjecture.PartI.InertiaProlongation
import SectionConjecture.PartI.MarkedSection
import SectionConjecture.Standard.FiniteCurveField
import SectionConjecture.Standard.ValuationInertia

/-!
# The geometric function field as a curve over the algebraic constants

The compositum `K₀` of `F` and the algebraic constants `k̄` is the function field of a curve over
`k̄`, and so is each finite extension of `K₀`. Outside the places in `RamifiesOver` the inertia
groups of a finite Galois extension of `K₀` are trivial. Used for §3 (`prop:patching`) of *The
p-adic section conjecture* (6 October 2026).
-/

namespace SectionConjecture.Phase2

open _root_.ValuationSubring
open scoped Pointwise

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

variable (k F) in
/-- The algebraic constants in the geometric function field (see *The p-adic section conjecture*, 6
October 2026, §3, `prop:patching`). -/
noncomputable abbrev constantsAlgebra : Algebra (Kbar k F) K₀ :=
  ((algebraMap (Kbar k F) (Ω F)).codRestrict K₀ fun c ↦
    IntermediateField.subset_adjoin F _ c.2).toAlgebra

attribute [local instance] constantsAlgebra

/-- The embeddings of the algebraic constants into `K₀` and then into `Ω` agree with their original
embedding in `Ω` (see *The p-adic section conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem isScalarTower_constants : IsScalarTower (Kbar k F) K₀ (Ω F) :=
  .of_algebraMap_eq fun _ ↦ rfl

attribute [local instance] isScalarTower_constants

/-- `K₀` is the function field of a curve over the algebraic constants (see *The p-adic section
conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem isCurveFunctionField_adjoin [CharZero k] (hF : IsCurveFunctionField k F) :
    IsCurveFunctionField (Kbar k F) K₀ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  let B : IntermediateField (Kbar k F) (Ω F) :=
    (K₀).toSubfield.toIntermediateField
      fun c ↦ IntermediateField.subset_adjoin F _ c.property
  have hB : B.toSubfield = (algebraMap F (Ω F)).fieldRange ⊔ (Kbar k F).toSubfield := by
    have h : B.toSubfield = (K₀).toSubfield := Subfield.ext fun _ ↦ Iff.rfl
    rw [h, IntermediateField.adjoin_toSubfield, Subfield.closure_union]
    congr 1
    · rw [← RingHom.coe_fieldRange, Subfield.closure_eq]
    · exact Subfield.closure_eq (Kbar k F).toSubfield
  let r : B →+* K₀ := (algebraMap B (Ω F)).codRestrict K₀ fun x ↦ x.property
  let : Algebra B K₀ := r.toAlgebra
  have : IsScalarTower (Kbar k F) B K₀ := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional B K₀ := RingHom.finite_algebraMap.mp
    (RingHom.Finite.of_surjective r fun y ↦ ⟨⟨y, y.2⟩, Subtype.ext rfl⟩)
  exact Standard.curve_of_finite_extension_of_isAlgClosed (E := B)
    (isCurve_geometric_compositum hF B hB)

/-- A finite extension of `K₀` is the function field of a curve over the algebraic constants (see
*The p-adic section conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem isCurveFunctionField_of_finite_adjoin [CharZero k] (hF : IsCurveFunctionField k F)
    (D : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ D] :
    IsCurveFunctionField (Kbar k F) D := by
  have : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  exact Standard.curve_of_finite_extension_of_isAlgClosed (E := K₀) (isCurveFunctionField_adjoin hF)

/-- An inertia automorphism of a finite Galois extension of `K₀` is trivial if no prolongation of
the valuation lies over a place in `RamifiesOver` (see *The p-adic section conjecture*, 6
October 2026, §3, `prop:patching`). -/
theorem eq_one_of_not_ramifiesOver [CharZero k] (hF : IsCurveFunctionField k F)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] [IsGalois K₀ E]
    (V : ValuationSubring E) (hV : ∀ c : Kbar k F, algebraMap K₀ E (algebraMap _ K₀ c) ∈ V)
    (hne : V ≠ ⊤) (σ : Gal(E / K₀)) (hσV : ∀ x : E, σ x ∈ V ↔ x ∈ V)
    (hσr : ∀ x : V, V.valuation (σ x.val - x.val) < 1)
    (hram : ∀ (W : ValuationSubring (Ω F)) (P : Place k F), LiesOver k F W P →
      W.comap (algebraMap E (Ω F)) = V → ¬ RamifiesOver E P) : σ = 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap F K₀).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  have : IsAlgClosure E (Ω F) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K₀) E⟩
  have : Normal K₀ (Ω F) := normal_iff.mpr fun x ↦
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K₀) (K₁ := E) (Ω F) σ
  have hτσ (x : E) : τ (algebraMap E (Ω F) x) = algebraMap E (Ω F) (σ x) := by
    rw [← hτ]
    exact (τ.restrictNormal_commutes E x).symm
  obtain ⟨W, g, hW, hg, he⟩ :=
    PartI.exists_inertia_lift_of_valuation τ σ hτσ V hσV hσr
  have hWV (x : E) : algebraMap E (Ω F) x ∈ W ↔ x ∈ V := by rw [← hW]; rfl
  rcases PartI.forall_mem_or_exists_liesOver hF W fun a ↦
    (hWV (algebraMap K₀ E (algebraMap _ K₀ (algebraMap k (Kbar k F) a)))).mpr (hV _) with
    h | ⟨P, hP⟩
  · exact absurd (top_unique fun x _ ↦ (hWV x).mp (h _)) hne
  have hnot := hram W P hP hW
  let g' : decompositionSubgroup F W := ⟨g.val.restrictScalars F, by
    have h1 : g.val • W = W := MulAction.mem_stabilizer_iff.mp g.2
    refine MulAction.mem_stabilizer_iff.mpr (SetLike.ext fun x ↦ ?_)
    exact SetLike.ext_iff.mp h1 x⟩
  have hg' : g' ∈ inertiaSubgroup F W :=
    (mem_inertiaSubgroup_iff_sub_mem_nonunits g').mpr
      ((mem_inertiaSubgroup_iff_sub_mem_nonunits g).mp hg)
  refine AlgEquiv.ext fun x ↦ (algebraMap E (Ω F)).injective ?_
  rw [← he]
  by_contra hx
  exact hnot ⟨W, hP, g', hg', x, x.2, hx⟩

end SectionConjecture.Phase2
