import SectionConjecture.PartI.InertiaLift
import SectionConjecture.Phase2.DecompositionDensity

/-!
# Finite covers in the p-adic completion theorem

The two stages in Sections 4 and 6 of *The p-adic section conjecture* produce
embeddings over the geometric base into completions of auxiliary covers.
We pass from those embeddings to approximation of the specified elements
of the algebraic closure using the horizontal Galois closure lemma of §3.
-/

namespace SectionConjecture.Phase2

open UniformSpace

/-- Two embeddings of a normal extension into a common field have the same image. -/
private theorem mem_fieldRange_of_normal {k L N : Type*} [Field k] [Field L] [Field N]
    [Algebra k L] [Algebra k N] [Normal k L] (i j : L →ₐ[k] N) (x : L) :
    ∃ t, i t = j x := by
  let : Normal k j.fieldRange := j.equivFieldRange.transfer_normal.mp inferInstance
  let f := i.comp j.equivFieldRange.symm.toAlgHom
  have hj : j x ∈ f.fieldRange := by
    rw [AlgHom.fieldRange_of_normal]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hj
  exact ⟨j.equivFieldRange.symm y, hy⟩

/-- The completion form of the normality step in §6 of *The p-adic section conjecture*.
If a normal field embeds over the base into the closure of a subfield in the valued completion,
each element of the specified normal subfield can be approximated in the original valuation. -/
theorem valuation_approx_of_normal_completion_embedding {k M Γ₀ : Type*} [Field k] [Field M]
    [Algebra k M] [LinearOrderedCommGroupWithZero Γ₀] [Valued M Γ₀]
    (E D : IntermediateField k M) [Normal k E] :
    letI : Algebra k (Completion M) :=
      ((algebraMap M (Completion M)).comp (algebraMap k M)).toAlgebra
    ∀ i : E →ₐ[k] Completion M, (∀ t, i t ∈ closure ((↑) '' (D : Set M))) →
      ∀ x ∈ E, ∀ b : M, b ≠ 0 → ∃ y ∈ D, Valued.v (x - y) < Valued.v b := by
  let : Algebra k (Completion M) :=
    ((algebraMap M (Completion M)).comp (algebraMap k M)).toAlgebra
  let j : M →ₐ[k] Completion M :=
    { toRingHom := algebraMap M (Completion M)
      commutes' := fun _ ↦ rfl }
  intro i h x hx b hb
  obtain ⟨t, ht⟩ := mem_fieldRange_of_normal i (j.comp E.val) ⟨x, hx⟩
  change i t = (x : Completion M) at ht
  have hxD : x ∈ closure (D : Set M) := by
    rw [Completion.isDenseInducing_coe.isInducing.closure_eq_preimage_closure_image]
    have hh := h t
    rw [ht] at hh
    exact hh
  let v : Valuation M Γ₀ := Valued.v
  let B : Set M := {z | v.restrict (x - z) < v.restrict b}
  have hB : IsOpen B :=
    (Valued.isOpen_ball M (v.restrict b)).preimage (continuous_const.sub continuous_id)
  have hxB : x ∈ B := by
    change v.restrict (x - x) < v.restrict b
    rw [v.restrict_lt_iff, sub_self, map_zero]
    exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr hb)
  obtain ⟨y, hyB, hyD⟩ := (mem_closure_iff.mp hxD) B hB hxB
  exact ⟨y, hyD, v.restrict_lt_iff.mp hyB⟩

/-- An element belongs to the maximal horizontally unramified field exactly when
every inertia element at a closed point fixes it. This is the unramified field
`\widetilde K` in the p-adic section conjecture preprint, Sections 2 and 6. -/
theorem mem_fixedField_inertiaKernel_iff {k F : Type} [Field k] [CharZero k]
    [Field F] [Algebra k F] (x : Ω F) :
    x ∈ IntermediateField.fixedField (inertiaKernel k F) ↔
      ∀ σ ∈ inertiaSet k F, σ x = x := by
  rw [IntermediateField.mem_fixedField_iff]
  constructor
  · intro h σ hσ
    exact h σ (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hσ))
  · intro h
    let H := MulAction.stabilizer Gal(Ω F / F) x
    have hH : IsClosed (H : Set Gal(Ω F / F)) :=
      H.isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral x)
    have hker : inertiaKernel k F ≤ H := by
      refine Subgroup.topologicalClosure_minimal _ ?_ hH
      rw [Subgroup.normalClosure, Subgroup.closure_le]
      intro τ hτ
      obtain ⟨σ, hσ, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hτ
      obtain ⟨γ, rfl⟩ := isConj_iff.mp hc
      exact MulAction.mem_stabilizer_iff.mpr (h _ (inertiaSet_conj_mem γ hσ))
    intro σ hσ
    exact MulAction.mem_stabilizer_iff.mp (hker hσ)

/-- Approximation in a valuation ball composes through an intermediate field.
This is the transitivity of approximation used for the two inclusions in the
proof of Theorem `thm:completion` in the p-adic section conjecture preprint. -/
theorem exists_approximation_of_intermediateField {M B : Type} [Field M] [Field B]
    [Algebra B M] (V : ValuationSubring M) {x b : M} (D : IntermediateField B M)
    (h1 : ∃ y ∈ D, V.valuation (x - y) < V.valuation b) (A : Set M)
    (h2 : ∀ y ∈ D, ∃ z ∈ A, V.valuation (y - z) < V.valuation b) :
    ∃ z ∈ A, V.valuation (x - z) < V.valuation b := by
  obtain ⟨y, hy, hxy⟩ := h1
  obtain ⟨z, hz, hyz⟩ := h2 y hy
  exact ⟨z, hz, by simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt hxy hyz⟩

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

open IntermediateField in
/-- The Galois closure part of `lem:horizontal-closure` in the completion theorem.
If the `n`-th powers of horizontal inertia elements fix a finite extension,
they also fix its Galois closure over the geometric base. -/
theorem exists_galois_fixed_by_inertia_powers (D : IntermediateField K₀ (Ω F))
    [FiniteDimensional K₀ D] (n : ℕ)
    (hD : ∀ σ ∈ inertiaSet k F, ∀ x ∈ D, (σ ^ n) x = x) :
    ∃ E : IntermediateField K₀ (Ω F), D ≤ E ∧ FiniteDimensional K₀ E ∧ IsGalois K₀ E ∧
      ∀ σ ∈ inertiaSet k F, ∀ x ∈ E, (σ ^ n) x = x := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let E := normalClosure K₀ D (Ω F)
  refine ⟨E, le_normalClosure D, inferInstance, inferInstance, ?_⟩
  intro σ hσ x hx
  let g : Gal(Ω F / K₀) :=
    AlgEquiv.ofRingEquiv (f := (σ ^ n).toRingEquiv) fun a =>
      hD σ hσ (algebraMap K₀ (Ω F) a) (D.algebraMap_mem a)
  have he : E ≤ fixedField (Subgroup.zpowers g) := by
    change normalClosure K₀ D (Ω F) ≤ _
    rw [normalClosure_def'' D]
    refine iSup_le fun γ => ?_
    rintro x ⟨y, hy, rfl⟩
    let δ : Gal(Ω F / F) := γ.restrictScalars F
    have h := hD _ (inertiaSet_conj_mem δ⁻¹ hσ) y hy
    rw [conj_pow, inv_inv] at h
    change δ.symm ((σ ^ n) (δ y)) = y at h
    have hfix : g (γ y) = γ y := by
      change (σ ^ n) (δ y) = δ y
      simpa only [AlgEquiv.apply_symm_apply] using congrArg δ h
    rw [mem_fixedField_iff]
    rintro _ ⟨m, rfl⟩
    exact MulAction.mem_fixedBy_zpow (show γ y ∈ MulAction.fixedBy (Ω F) g from hfix) m
  exact (mem_fixedField_iff _ _).mp (he hx) g (Subgroup.mem_zpowers g)

/-- The output of patching and point transfer in §3 of *The p-adic section
conjecture* (`prop:patching`, `lem:point-transfer`). An auxiliary cover with
function field `D` has horizontal inertia of exponent dividing `n`. The chosen
valuation embeds `D` into its completion inside the completed algebraic closure.
This completion contains a copy of the input function field `E` over the
geometric base. -/
def HasCoverTransfer (W : ValuationSubring (Ω F)) (E : IntermediateField K₀ (Ω F))
    (n : ℕ) : Prop :=
  letI := Valued.mk' W.valuation
  letI : Algebra K₀ (Completion (Ω F)) :=
    ((algebraMap (Ω F) (Completion (Ω F))).comp (algebraMap K₀ (Ω F))).toAlgebra
  ∃ D : IntermediateField K₀ (Ω F), FiniteDimensional K₀ D ∧
    (∀ σ ∈ inertiaSet k F, ∀ x ∈ D, (σ ^ n) x = x) ∧
    ∃ i : E →ₐ[K₀] Completion (Ω F),
      ∀ x : E, i x ∈ closure ((↑) '' (D : Set (Ω F)))

/-- Every element of the chosen algebraic closure is contained in a finite Galois
extension of the geometric function field, the last step of §6 (`sec:realization`). -/
theorem exists_finiteGalois_over_constants (x : Ω F) :
    ∃ E : IntermediateField K₀ (Ω F), FiniteDimensional K₀ E ∧ IsGalois K₀ E ∧ x ∈ E := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap F K₀).injective
  let : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  let E := FiniteGaloisIntermediateField.adjoin K₀ {x}
  exact ⟨E.toIntermediateField, inferInstance, inferInstance,
    FiniteGaloisIntermediateField.subset_adjoin K₀ {x} rfl⟩

omit [CharZero k] in
/-- If the inertia bound holds already, the given cover itself suffices. This
includes the empty branch locus cases in §§4 and 6. -/
theorem HasCoverTransfer.of_inertia_powers (W : ValuationSubring (Ω F))
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] (n : ℕ)
    (hE : ∀ σ ∈ inertiaSet k F, ∀ x ∈ E, (σ ^ n) x = x) : HasCoverTransfer W E n := by
  let := Valued.mk' W.valuation
  let : Algebra K₀ (Completion (Ω F)) :=
    ((algebraMap (Ω F) (Completion (Ω F))).comp (algebraMap K₀ (Ω F))).toAlgebra
  let j : Ω F →ₐ[K₀] Completion (Ω F) :=
    { toRingHom := algebraMap _ _
      commutes' := fun _ ↦ rfl }
  exact ⟨E, inferInstance, hE, j.comp E.val, fun x ↦ subset_closure ⟨x, x.property, rfl⟩⟩

/-- **Normality in the two stages**, §§4 and 6 of *The p-adic section conjecture*.
The input field is normal, so point transfer gives approximations on its specified
copy. Pass to the Galois closure of the auxiliary cover without changing the
bound on horizontal inertia. -/
theorem HasCoverTransfer.exists_galois_approximation {W : ValuationSubring (Ω F)}
    {E : IntermediateField K₀ (Ω F)} [Normal K₀ E] {n : ℕ} (h : HasCoverTransfer W E n) :
    ∃ D : IntermediateField K₀ (Ω F), FiniteDimensional K₀ D ∧ IsGalois K₀ D ∧
      (∀ σ ∈ inertiaSet k F, ∀ x ∈ D, (σ ^ n) x = x) ∧
      ∀ x ∈ E, ∀ b : Ω F, b ≠ 0 → ∃ y ∈ D, W.valuation (x - y) < W.valuation b := by
  let := Valued.mk' W.valuation
  obtain ⟨A, _, hA, i, hi⟩ := h
  obtain ⟨D, hAD, hfin, hgal, hd⟩ := exists_galois_fixed_by_inertia_powers A n hA
  refine ⟨D, hfin, hgal, hd, fun x hx b hb ↦ ?_⟩
  obtain ⟨y, hy, hv⟩ := valuation_approx_of_normal_completion_embedding E A i hi x hx b hb
  exact ⟨y, hAD hy, hv⟩

/-- **Combining the two stages of the completion theorem** (`thm:completion`, §6).
Approximate first by a cover with horizontal indices dividing `ℓ`, then approximate
on this Galois cover by an unramified one. Both approximations use the given
prolongation and the same open valuation ball. -/
theorem dense_unramified_of_cover_transfers (W : ValuationSubring (Ω F)) (ℓ : ℕ)
    (htame : ∀ (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] [IsGalois K₀ E],
      (∀ σ ∈ inertiaSet k F, ∀ x ∈ E, (σ ^ ℓ) x = x) → HasCoverTransfer W E 1)
    (hgen : ∀ (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] [IsGalois K₀ E],
      HasCoverTransfer W E ℓ) :
    ∀ x b : Ω F, b ≠ 0 → ∃ y ∈ IntermediateField.fixedField (inertiaKernel k F),
      W.valuation (x - y) < W.valuation b := by
  intro x b hb
  obtain ⟨E, _, _, hx⟩ := exists_finiteGalois_over_constants (k := k) x
  obtain ⟨D, _, _, hD, happrox⟩ := (hgen E).exists_galois_approximation
  obtain ⟨A, _, _, hA, happrox'⟩ := (htame D hD).exists_galois_approximation
  refine exists_approximation_of_intermediateField W D (happrox x hx b hb) _ fun y hy ↦ ?_
  obtain ⟨z, hz, hv⟩ := happrox' y hy b hb
  refine ⟨z, (mem_fixedField_inertiaKernel_iff z).mpr fun σ hσ ↦ ?_, hv⟩
  simpa only [pow_one] using hA σ hσ z hz

open scoped Pointwise in
/-- Point transfer in §3 (`lem:point-transfer`) of *The p-adic section conjecture*.
The image of the inclusion of `D` under an equivariant map of sheets induces
an embedding of `E` into the closure of `D` in the valued completion. -/
theorem exists_completion_embedding_of_sheet_map
    (W : ValuationSubring (Ω F)) (hr : IsCoatom W)
    (hn : ∃ u : K₀, algebraMap K₀ (Ω F) u ∉ W)
    (E D : IntermediateField K₀ (Ω F))
    (φ : (D →ₐ[K₀] Ω F) → (E →ₐ[K₀] Ω F))
    (hφ : ∀ σ ∈ ValuationSubring.decompositionSubgroup K₀ W, ∀ i : D →ₐ[K₀] Ω F,
      φ (σ.toAlgHom.comp i) = σ.toAlgHom.comp (φ i)) :
    letI := Valued.mk' W.valuation
    letI : Algebra K₀ (Completion (Ω F)) :=
      ((algebraMap (Ω F) (Completion (Ω F))).comp (algebraMap K₀ (Ω F))).toAlgebra
    ∃ i : E →ₐ[K₀] Completion (Ω F), ∀ x : E, i x ∈ closure ((↑) '' (D : Set (Ω F))) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let : CharZero D := charZero_of_injective_algebraMap (algebraMap F D).injective
  let : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  let : IsAlgClosure D (Ω F) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K₀) D⟩
  have hnD : ∃ u : D, algebraMap D (Ω F) u ∉ W := by
    obtain ⟨u, hu⟩ := hn
    exact ⟨algebraMap K₀ D u, by rwa [← IsScalarTower.algebraMap_apply K₀ D (Ω F)]⟩
  let := Valued.mk' W.valuation
  let : Algebra K₀ (Completion (Ω F)) :=
    ((algebraMap (Ω F) (Completion (Ω F))).comp (algebraMap K₀ (Ω F))).toAlgebra
  let j : Ω F →ₐ[K₀] Completion (Ω F) :=
    { toRingHom := algebraMap _ _
      commutes' := fun _ ↦ rfl }
  refine ⟨j.comp (φ D.val), fun x ↦ ?_⟩
  have hx : φ D.val x ∈ closure (D : Set (Ω F)) := by
    have hrange : Set.range (algebraMap D (Ω F)) = (D : Set (Ω F)) := Subtype.range_val
    rw [← hrange]
    refine mem_closure_of_decomposition_fixed W hr hnD _ ?_
    intro σ hσ
    let τ := σ.restrictScalars K₀
    have hτ : τ ∈ ValuationSubring.decompositionSubgroup K₀ W :=
      MulAction.mem_stabilizer_iff.mpr hσ
    have hi : τ.toAlgHom.comp D.val = D.val := AlgHom.ext fun y ↦ σ.commutes y
    have h := hφ τ hτ D.val
    rw [hi] at h
    exact DFunLike.congr_fun h.symm x
  exact mem_closure_image (Completion.continuous_coe (Ω F)).continuousAt hx

open scoped Pointwise in
/-- Point transfer in §3 (`lem:point-transfer`) of *The p-adic section conjecture*,
used in §§4 and 6. The decomposition group of `W` acts by postcomposition on the
sheets of the geometric generic fibre. An equivariant map sends the inclusion of
`D` to an embedding of `E` whose values lie in the closure of `D`. -/
theorem HasCoverTransfer.of_sheet_map (W : ValuationSubring (Ω F)) (hr : IsCoatom W)
    (hn : ∃ u : K₀, algebraMap K₀ (Ω F) u ∉ W)
    (E D : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ D] (n : ℕ)
    (hD : ∀ σ ∈ inertiaSet k F, ∀ x ∈ D, (σ ^ n) x = x)
    (φ : (D →ₐ[K₀] Ω F) → (E →ₐ[K₀] Ω F))
    (hφ : ∀ σ ∈ ValuationSubring.decompositionSubgroup K₀ W, ∀ i : D →ₐ[K₀] Ω F,
      φ (σ.toAlgHom.comp i) = σ.toAlgHom.comp (φ i)) : HasCoverTransfer W E n := by
  exact ⟨D, inferInstance, hD, exists_completion_embedding_of_sheet_map W hr hn E D φ hφ⟩

end SectionConjecture.Phase2
