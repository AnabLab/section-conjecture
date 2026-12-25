import SectionConjecture.Curves.BranchPlaces

/-!
# Projection to the projective line and inertia in a tower of function fields
-/

namespace SectionConjecture

open scoped IntermediateField

/-- A curve function field is a finite extension of a rational function field in
one variable, viewed as an intermediate field containing the given constants. -/
theorem IsCurveFunctionField.exists_rational_subfield {K F : Type} [Field K] [Field F]
    [Algebra K F] (hF : IsCurveFunctionField K F) :
    ∃ T : IntermediateField K F, FiniteDimensional T F ∧ IsCurveFunctionField K T ∧
      Nonempty (T ≃ₐ[K] RatFunc K) := by
  obtain ⟨t, ht, hfin⟩ := hF.isFunctionField.exists_finite
  let T := K⟮t⟯
  let : FiniteDimensional T F := hfin
  refine ⟨T, hfin, ⟨?_, ?_, ?_⟩, ⟨(RatFunc.algEquivOfTranscendental t ht).symm⟩⟩
  · exact IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton t)))
  · simpa only [trdeg_eq_zero (R := T) (A := F), add_zero, hF.trdeg_eq_one] using
      trdeg_add_eq K T (A := F)
  · intro x hx
    obtain ⟨a, ha⟩ := hF.algClosed (x : F) (IntermediateField.isAlgebraic_iff.mp hx)
    exact ⟨a, Subtype.ext ha⟩

end SectionConjecture

namespace SectionConjecture

open ValuationSubring IsLocalRing
open scoped Pointwise

variable {K F T : Type} [Field K] [Field F] [Field T]
  [Algebra K T] [Algebra K F] [Algebra T F] [hKTF : IsScalarTower K T F]

include hKTF in
/-- A prolongation of a place of the intermediate field induces a place of the curve. -/
theorem exists_liesOver_of_liesOver_intermediate [CharZero K]
    (hF : IsCurveFunctionField K F) (P : Place K T) (W : ValuationSubring (Ω F))
    (h : ∀ x : T, algebraMap T (Ω F) x ∈ W ↔ (x = 0 ∨ 0 ≤ P.ord x)) :
    ∃ Q : Place K F, LiesOver K F W Q := by
  let : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
  let V := W.comap (algebraMap F (Ω F))
  have htop : V ≠ ⊤ := by
    intro he
    obtain ⟨x, hx, hxord⟩ := P.exists_ord_one_ne_zero
    have hm : algebraMap T F x⁻¹ ∈ V := he ▸ trivial
    change algebraMap F (Ω F) (algebraMap T F x⁻¹) ∈ W at hm
    rw [← IsScalarTower.algebraMap_apply T F] at hm
    rcases (h _).mp hm with hzero | hord
    · exact inv_ne_zero hx hzero
    · rw [P.ord_inv hx, hxord] at hord
      omega
  let Q : WeilCurves.FunctionField.Place K F :=
    ⟨V, htop, fun a ↦ by
      change algebraMap F (Ω F) (algebraMap K F a) ∈ W
      rw [IsScalarTower.algebraMap_apply K T F, ← IsScalarTower.algebraMap_apply T F (Ω F)]
      exact (h _).mpr (.inr (P.ord_algebraMap a).ge)⟩
  exact ⟨Place.ofWC Q, fun x ↦ Q.mem_iff_ord_nonneg (f := x)⟩

/-- An element of the decomposition group is inertial iff it moves every integral element by a
nonunit. -/
theorem mem_inertiaSubgroup_iff_sub_mem_nonunits {E L : Type*}
    [Field E] [Field L] [Algebra E L] {W : ValuationSubring L}
    (τ : decompositionSubgroup E W) :
    τ ∈ inertiaSubgroup E W ↔ ∀ x : W, τ.val (x : L) - (x : L) ∈ W.nonunits := by
  rw [inertiaSubgroup, MonoidHom.mem_ker, RingEquiv.ext_iff]
  constructor
  · intro h x
    have hx : residue W (τ • x) = residue W x := by
      rw [ResidueField.residue_smul]
      exact h (residue W x)
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← coe_mem_nonunits_iff] at hx
    exact hx
  · intro h x
    obtain ⟨y, rfl⟩ := residue_surjective x
    change τ • residue W y = residue W y
    rw [← ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
      residue_eq_zero_iff, ← coe_mem_nonunits_iff]
    exact h y

include hKTF in
/-- An automorphism over the curve field that restricts to inertia above an intermediate place
acts trivially on the maximal unramified extension of the curve field. -/
theorem mem_inertiaKernel_of_inertia_intermediate [CharZero K]
    (hF : IsCurveFunctionField K F) (P : Place K T) (W : ValuationSubring (Ω F))
    (h : ∀ x : T, algebraMap T (Ω F) x ∈ W ↔ (x = 0 ∨ 0 ≤ P.ord x))
    (σ : Gal(Ω F / F)) (hσ : ∃ τ ∈ inertiaSubgroup T W, τ.val = σ.restrictScalars T) :
    σ ∈ inertiaKernel K F := by
  obtain ⟨Q, hQ⟩ := exists_liesOver_of_liesOver_intermediate hF P W h
  obtain ⟨τ, hτ, he⟩ := hσ
  have hd : σ ∈ decompositionSubgroup F W := by
    apply MulAction.mem_stabilizer_iff.mpr
    change (σ.restrictScalars T) • W = W
    rw [← he]
    exact MulAction.mem_stabilizer_iff.mp τ.property
  have hi : (⟨σ, hd⟩ : decompositionSubgroup F W) ∈ inertiaSubgroup F W := by
    rw [mem_inertiaSubgroup_iff_sub_mem_nonunits]
    intro x
    change (σ.restrictScalars T) x - (x : Ω F) ∈ W.nonunits
    rw [← he]
    exact (mem_inertiaSubgroup_iff_sub_mem_nonunits τ).mp hτ x
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure
    (show σ ∈ inertiaSet K F from ⟨W, Q, hQ, ⟨σ, hd⟩, hi, rfl⟩))

/-- Inertia in the automorphisms over the intermediate field, at prolongations of the places in
the given set. -/
def inertiaSetOverPlaces (M : Type) [Field M] [Algebra T M] (U : Set (Place K T)) :
    Set Gal(M / T) :=
  {σ | ∃ (W : ValuationSubring M) (P : Place K T), P ∈ U ∧
    (∀ x : T, algebraMap T M x ∈ W ↔ (x = 0 ∨ 0 ≤ P.ord x)) ∧
    ∃ τ ∈ inertiaSubgroup T W, τ.val = σ}

/-- A conjugate inertia element is inertial at the transported prolongation of the same
intermediate place. -/
theorem inertiaSetOverPlaces_conj_mem {M : Type} [Field M] [Algebra T M]
    (U : Set (Place K T)) (g : Gal(M / T)) {σ : Gal(M / T)}
    (hσ : σ ∈ inertiaSetOverPlaces M U) :
    g * σ * g⁻¹ ∈ inertiaSetOverPlaces M U := by
  obtain ⟨W, P, hP, hW, τ, hτ, rfl⟩ := hσ
  let V := g • W
  have hV (x : T) : algebraMap T M x ∈ V ↔ (x = 0 ∨ 0 ≤ P.ord x) := by
    rw [show V = g • W from rfl, mem_pointwise_smul_iff_inv_smul_mem,
      AlgEquiv.smul_def, AlgEquiv.commutes]
    exact hW x
  let τ' : decompositionSubgroup T V :=
    ⟨g * τ.val * g⁻¹, MulAction.mem_stabilizer_iff.mpr (by
      dsimp only [V]
      rw [mul_smul, inv_smul_smul, mul_smul, MulAction.mem_stabilizer_iff.mp τ.property])⟩
  refine ⟨V, P, hP, hV, τ', (mem_inertiaSubgroup_iff_sub_mem_nonunits τ').mpr ?_, rfl⟩
  intro x
  let y : W := ⟨g⁻¹ • (x : M), mem_pointwise_smul_iff_inv_smul_mem.mp x.property⟩
  have hy : τ.val y - (y : M) ∈ W.nonunits :=
    (mem_inertiaSubgroup_iff_sub_mem_nonunits τ).mp hτ y
  have hdiff : τ'.val x - (x : M) = g • (τ.val y - (y : M)) := by
    change (g * τ.val * g⁻¹) • (x : M) - (x : M) =
      g • (τ.val • (g⁻¹ • (x : M)) - g⁻¹ • (x : M))
    rw [smul_sub, smul_inv_smul, mul_smul, mul_smul]
  rw [hdiff, mem_nonunits_iff_or, ← smul_inv'', smul_mem_pointwise_smul_iff,
    AlgEquiv.smul_def, map_eq_zero_iff g g.injective]
  rw [mem_nonunits_iff_or] at hy
  exact hy

end SectionConjecture

namespace SectionConjecture.Standard

open scoped Topology

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- View an automorphism of the algebraic closure fixing `F` as one fixing the subfield `T`. -/
noncomputable def lineInclusion (T : IntermediateField K F) : Gal(Ω F / F) →* Gal(Ω F / T) :=
  AlgEquiv.restrictScalarsHom T

@[simp]
lemma lineInclusion_apply (T : IntermediateField K F) (σ : Gal(Ω F / F)) (z : Ω F) :
    lineInclusion T σ z = σ z := rfl

/-- Restriction of scalars does not change the underlying automorphism. -/
theorem lineInclusion_injective (T : IntermediateField K F) :
    Function.Injective (lineInclusion T) :=
  AlgEquiv.restrictScalarsHom_injective T

/-- The range of the inclusion consists of the automorphisms fixing the image of `F`. -/
theorem mem_lineInclusion_range_iff (T : IntermediateField K F) (σ : Gal(Ω F / T)) :
    σ ∈ (lineInclusion T).range ↔ ∀ x : F, σ (algebraMap F (Ω F) x) = algebraMap F (Ω F) x := by
  constructor
  · rintro ⟨τ, rfl⟩ x
    exact τ.commutes x
  · intro h
    exact ⟨{ σ.toRingEquiv with commutes' := h }, AlgEquiv.ext fun _ ↦ rfl⟩

/-- The inclusion is continuous for the Krull topologies. Fixing a finite set of
linear generators of a finite subextension over `T` suffices to fix that subextension. -/
theorem continuous_lineInclusion (T : IntermediateField K F) :
    Continuous (lineInclusion T) := by
  refine continuous_of_continuousAt_one (lineInclusion T) (continuousAt_def.mpr fun U hU => ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E, hE, hEU⟩ := hU
  let : FiniteDimensional T E := hE
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := T) (M := E)
  let V : Set Gal(Ω F / F) := ⋂ i, MulAction.stabilizer Gal(Ω F / F) (b i : Ω F)
  have hV : IsOpen V := isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  refine Filter.mem_of_superset (hV.mem_nhds (Set.mem_iInter.mpr fun i => one_mem _)) ?_
  intro σ hσ
  apply hEU
  have hfix : ((lineInclusion T σ).toLinearMap ∘ₗ E.val.toLinearMap) = E.val.toLinearMap := by
    refine LinearMap.ext_on_range hb fun i => ?_
    exact Set.mem_iInter.mp hσ i
  exact (IntermediateField.mem_fixingSubgroup_iff E _).mpr fun x hx =>
    LinearMap.congr_fun hfix ⟨x, hx⟩

/-- If `F/T` is finite, the fixing subgroup of `F` is open in the Krull topology. -/
theorem isOpen_range_lineInclusion (T : IntermediateField K F) [FiniteDimensional T F] :
    IsOpen ((lineInclusion T).range : Set Gal(Ω F / T)) := by
  let f := IsScalarTower.toAlgHom T F (Ω F)
  let : FiniteDimensional T f.fieldRange := f.equivFieldRange.toLinearEquiv.finiteDimensional
  have heq : (lineInclusion T).range = f.fieldRange.fixingSubgroup := by
    ext σ
    rw [mem_lineInclusion_range_iff, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro h _ ⟨x, rfl⟩
      exact h x
    · intro h x
      exact h (f x) ⟨x, rfl⟩
  rw [heq]
  exact f.fieldRange.fixingSubgroup_isOpen

end SectionConjecture.Standard

namespace SectionConjecture.Standard

/-- The subgroup of `Gal(M/T)` fixing every element of `M` algebraic over `K`. -/
def constantsFixing (K T M : Type) [Field K] [Field T] [Field M] [Algebra K M]
    [Algebra T M] : Subgroup Gal(M / T) where
  carrier := {σ | ∀ x : M, IsAlgebraic K x → σ x = x}
  one_mem' := fun _ _ ↦ rfl
  mul_mem' := by
    intro σ τ hσ hτ x hx
    change σ (τ x) = x
    rw [hτ x hx, hσ x hx]
  inv_mem' := by
    intro σ hσ x hx
    change σ.symm x = x
    exact (congrArg σ.symm (hσ x hx)).symm.trans (σ.symm_apply_apply x)

/-- The subgroup fixing the constants is closed for the Krull topology. -/
theorem isClosed_constantsFixing (K T M : Type) [Field K] [Field T] [Field M]
    [Algebra K M] [Algebra T M] [Algebra.IsIntegral T M] :
    IsClosed (constantsFixing K T M : Set Gal(M / T)) := by
  change IsClosed {σ : Gal(M / T) | ∀ x : M, IsAlgebraic K x → σ x = x}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_
  exact (MulAction.stabilizer Gal(M / T) x).isClosed_of_isOpen
    (stabilizer_isOpen_of_isIntegral x)

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- The kernel of restriction to `K̄` consists of the automorphisms fixing every element of
`Ω` algebraic over `K`. -/
theorem mem_ker_res_iff (σ : Gal(Ω F / F)) :
    σ ∈ (res K F).ker ↔ ∀ x : Ω F, IsAlgebraic K x → σ x = x := by
  constructor
  · intro h x hx
    let c : Kbar K F := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
    have hc := res_apply_coe K F σ c
    rw [MonoidHom.mem_ker.mp h, AlgEquiv.one_apply] at hc
    exact hc.symm
  · intro h
    refine MonoidHom.mem_ker.mpr (AlgEquiv.ext fun c ↦ Subtype.ext ?_)
    rw [res_apply_coe, AlgEquiv.one_apply]
    exact h c (mem_algebraicClosure_iff.mp c.property)

end SectionConjecture.Standard
