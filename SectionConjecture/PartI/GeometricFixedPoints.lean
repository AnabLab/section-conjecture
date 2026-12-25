import SectionConjecture.Standard.FixedPlaces
import SectionConjecture.PartI.MarkedGraphs
import SectionConjecture.PartI.IntrinsicDivisor
import SectionConjecture.Curves.Hurwitz

/-!
# Fixed points of an automorphism of the geometric curve

Draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.131–133: "a nonidentity automorphism has only
finitely many fixed points"). An automorphism `σ` of `Ω` that preserves the geometric function
field `K̄ · F` and is trivial on `K̄` restricts to an automorphism of the curve over `K̄`. If this
restriction is not the identity, its fixed points are finitely many points of the curve over `K̄`
(`Standard.finite_setOf_forall_apply_mem_iff`). Here the points are given by places of `Ω`.
-/

namespace SectionConjecture.PartI

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- Chevalley's extension theorem: a valuation subring extends along a field extension. -/
private theorem exists_prolongation {E M : Type} [Field E] [Field M] [Algebra E M]
    (V : ValuationSubring E) :
    ∃ W : ValuationSubring M, ∀ x : E, algebraMap E M x ∈ W ↔ x ∈ V := by
  let i := algebraMap E M
  let A := V.toLocalSubring.map i
  obtain ⟨W, hle, hloc⟩ := A.exists_le_valuationSubring
  refine ⟨W, fun x ↦ ⟨fun hx ↦ ?_, fun h ↦ hle ⟨x, h, rfl⟩⟩⟩
  by_contra hn
  have hx0 : x ≠ 0 := by rintro rfl; exact hn V.zero_mem
  let y : A.toSubring := ⟨i x⁻¹, x⁻¹, (V.mem_or_inv_mem x).resolve_left hn, rfl⟩
  have hy : IsUnit (Subring.inclusion hle y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨i x, hx⟩, Subtype.ext ?_⟩
    change i x⁻¹ * i x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hy)
  obtain ⟨w, hw, hwz⟩ := z.2
  have h1 : i (x⁻¹ * w) = 1 := by
    rw [map_mul, hwz]
    exact congrArg Subtype.val hz
  have hxw : x = w := (inv_mul_eq_one₀ hx0).mp (i.injective (by simpa using h1))
  exact hn (hxw ▸ hw)

/-- **The fixed points of an automorphism of the geometric curve** (draft Lemma 8.2,
`lem:graph`, cutjoint.tex l.131–133: "a nonidentity automorphism has only finitely many fixed
points"). Let `σ` be an automorphism of `Ω` that preserves `K̄ · F`, is trivial on `K̄` and moves
some element of `K̄ · F`. Then there are finitely many places `W i` of `Ω`, trivial on `K̄` and
nontrivial on `F`, such that every place of `Ω` that is trivial on `K̄`, nontrivial on `K̄ · F`
and stable under `σ` on `K̄ · F` agrees with one of them on `K̄ · F`.

Proof: `K̄ · F` is a function field of one variable over the algebraically closed field `K̄`
(`isCurve_adjoin_of_algebraic_constants`), and `σ` restricts to a nonidentity `K̄`-automorphism
of it. This automorphism fixes only finitely many places
(`Standard.finite_setOf_forall_apply_mem_iff`). Extend each of them to `Ω`. They are nontrivial
on `F`, since `Ω` is integral over `F`. -/
theorem exists_finite_fixed_points [CharZero K] (hF : IsCurveFunctionField K F)
    {σ : RingAut (Ω F)} (hσ : ∀ x, x ∈ geomField K F ↔ σ x ∈ geomField K F)
    (hK : ∀ c : Kbar K F, σ (c : Ω F) = c) {x : Ω F} (hx : x ∈ geomField K F) (hσx : σ x ≠ x) :
    ∃ (ι : Type) (_ : Finite ι) (W : ι → ValuationSubring (Ω F)),
      (∀ i, (∀ c : Kbar K F, (c : Ω F) ∈ W i) ∧ ∃ a : F, algebraMap F (Ω F) a ∉ W i) ∧
      ∀ V : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ V) →
        (∃ y ∈ geomField K F, y ∉ V) → (∀ y ∈ geomField K F, σ y ∈ V ↔ y ∈ V) →
          ∃ i, ∀ y ∈ geomField K F, y ∈ V ↔ y ∈ W i := by
  classical
  let C := Kbar K F
  let G : IntermediateField C (Ω F) := (geomField K F).toIntermediateField fun c ↦
    (le_sup_left : (Kbar K F).toSubfield ≤ geomField K F) c.property
  let f := IsScalarTower.toAlgHom K F (Ω F)
  have hG : G = IntermediateField.adjoin C (Set.range f) := by
    apply IntermediateField.toSubfield_injective
    have hC : Set.range (algebraMap C (Ω F)) = ((Kbar K F).toSubfield : Set (Ω F)) := by
      ext x
      exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ c.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    rw [IntermediateField.adjoin_toSubfield, hC, Subfield.closure_union, Subfield.closure_eq]
    change geomField K F = (Kbar K F).toSubfield ⊔ Subfield.closure (Set.range f.toRingHom)
    rw [← RingHom.coe_fieldRange, Subfield.closure_eq]
    rfl
  have hcurve : IsCurveFunctionField C G := hG.symm ▸ isCurve_adjoin_of_algebraic_constants hF f
  let : WeilCurves.FunctionField.IsFunctionField C G := hcurve.isFunctionField
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed K
  -- The restriction of `σ` to `K̄ · F`.
  let α : G ≃ₐ[C] G :=
    { toFun := fun y ↦ ⟨σ y, (hσ y).mp y.2⟩
      invFun := fun y ↦ ⟨σ.symm y, (hσ _).mpr (by rw [RingEquiv.apply_symm_apply]; exact y.2)⟩
      left_inv := fun y ↦ Subtype.ext (σ.symm_apply_apply (y : Ω F))
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply (y : Ω F))
      map_mul' := fun y z ↦ Subtype.ext (map_mul σ (y : Ω F) z)
      map_add' := fun y z ↦ Subtype.ext (map_add σ (y : Ω F) z)
      commutes' := fun c ↦ Subtype.ext (hK c) }
  have hα : α ≠ 1 := fun h ↦ hσx (congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx⟩))
  choose W hW using fun P : WeilCurves.FunctionField.Place C G ↦
    exists_prolongation (M := Ω F) P.1
  refine ⟨{P | ∀ y, α y ∈ P.1 ↔ y ∈ P.1},
    (Standard.finite_setOf_forall_apply_mem_iff hα).to_subtype, fun P ↦ W P.1,
    fun P ↦ ⟨fun c ↦ (hW P.1 (algebraMap C G c)).mpr (P.1.algebraMap_mem c), ?_⟩, ?_⟩
  · -- A place of `Ω` containing `F` contains the integral closure `Ω` of `F`.
    by_contra! h
    have hle : (integralClosure F (Ω F)).toSubring ≤ (W P.1).toSubring := by
      have : IsIntegrallyClosedIn (W P.1).toSubring (Ω F) :=
        inferInstanceAs (IsIntegrallyClosedIn (W P.1) (Ω F))
      exact Subring.integralClosure_le_iff.mpr h
    obtain ⟨y, hy⟩ : ∃ y, y ∉ P.1.1 := by
      by_contra! h'
      exact P.1.ne_top (top_unique fun y _ ↦ h' y)
    exact hy ((hW P.1 y).mp (hle (Algebra.IsIntegral.isIntegral (R := F) (y : Ω F))))
  · rintro V hVc ⟨y, hy, hyV⟩ hVσ
    let Q : WeilCurves.FunctionField.Place C G :=
      ⟨V.comap (algebraMap G (Ω F)), fun h ↦ hyV (by
        have : (⟨y, hy⟩ : G) ∈ V.comap (algebraMap G (Ω F)) := h ▸ trivial
        exact this), fun c ↦ hVc c⟩
    exact ⟨⟨Q, fun z ↦ hVσ z z.2⟩, fun z hz ↦ (hW Q ⟨z, hz⟩).symm⟩

end SectionConjecture.PartI
