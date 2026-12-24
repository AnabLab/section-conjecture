import SectionConjecture.Phase2.CollarTransfer

/-!
# The completed field at the exterior point

The uniform structure of a subfield is induced by its inclusion. Identify
its completion with its closure in the completed ambient field to transport
the affine evaluation of `lem:point-transfer` in the completion preprint.
-/

namespace SectionConjecture.Phase2

open UniformSpace

local instance {B M : Type*} [Field B] [Field M] [Algebra B M]
    [TopologicalSpace M] [IsTopologicalRing M] (D : IntermediateField B M) :
    IsTopologicalRing D :=
  inferInstanceAs (IsTopologicalRing D.toSubring)

local instance {B M : Type*} [Field B] [Field M] [Algebra B M]
    [UniformSpace M] [IsUniformAddGroup M] (D : IntermediateField B M) :
    IsUniformAddGroup D :=
  IsUniformInducing.isUniformAddGroup D.val.toAddMonoidHom
    isUniformEmbedding_subtype_val.isUniformInducing

section CompletionComparison

variable {B M Γ₀ : Type*} [Field B] [Field M] [Algebra B M]
  [LinearOrderedCommGroupWithZero Γ₀] [Valued M Γ₀]

private noncomputable def inclusionToCompletionClosure (D : IntermediateField B M) :
    D →+* completionClosure D :=
  ((algebraMap M (Completion M)).comp D.val.toRingHom).codRestrict (completionClosure D)
    (fun x => (mem_completionClosure_iff D _).mpr (subset_closure ⟨x, x.property, rfl⟩))

private theorem isUniformInducing_inclusionToCompletionClosure (D : IntermediateField B M) :
    IsUniformInducing (inclusionToCompletionClosure D) :=
  isUniformEmbedding_subtype_val.isUniformInducing.of_comp_iff.mp
    ((Completion.isUniformInducing_coe M).comp
      isUniformEmbedding_subtype_val.isUniformInducing)

private theorem completeSpace_completionClosure (D : IntermediateField B M) :
    CompleteSpace (completionClosure D) := by
  have he : (completionClosure D : Set (Completion M)) = closure ((↑) '' (D : Set M)) :=
    Set.ext (mem_completionClosure_iff D)
  exact (he.symm ▸ isClosed_closure).isComplete.completeSpace_coe

/-- The completion of an intermediate field in the induced uniformity is its
closure in the ambient valued completion. This identifies the completed
field at the generic point used in the point-transfer step of *The p-adic
section conjecture* (`lem:point-transfer`) with its specified image. -/
noncomputable def completionClosureEquiv (D : IntermediateField B M) :
    letI : Algebra B (Completion M) :=
      ((algebraMap M (Completion M)).comp (algebraMap B M)).toAlgebra
    letI : Algebra B (Completion D) :=
      ((algebraMap D (Completion D)).comp (algebraMap B D)).toAlgebra
    Completion D ≃ₐ[B] completionClosure D := by
  letI : Algebra B (Completion M) :=
    ((algebraMap M (Completion M)).comp (algebraMap B M)).toAlgebra
  letI : Algebra B (Completion D) :=
    ((algebraMap D (Completion D)).comp (algebraMap B D)).toAlgebra
  let H := completionClosure D
  have hset : (H : Set (Completion M)) = closure ((↑) '' (D : Set M)) :=
    Set.ext (mem_completionClosure_iff D)
  let : CompleteSpace H := completeSpace_completionClosure D
  let j := inclusionToCompletionClosure D
  have hj : IsUniformInducing j := isUniformInducing_inclusionToCompletionClosure D
  have hd : DenseRange j := by
    intro x
    rw [isUniformEmbedding_subtype_val.isInducing.closure_eq_preimage_closure_image,
      ← Set.range_comp]
    change (x : Completion M) ∈ closure (Set.range (((↑) : M → Completion M) ∘ Subtype.val))
    rw [Set.range_comp, Subtype.range_coe, ← hset]
    exact x.property
  let i := Completion.extensionHom j hj.uniformContinuous.continuous
  have hi (x : D) : i x = j x := Completion.extensionHom_coe j _ x
  have hu : IsUniformInducing i := Completion.isUniformInducing_extension hj
  have hsurj : Function.Surjective i := by
    intro x
    have hc : IsClosed (Set.range i) := hu.isComplete_range.isClosed
    have hr : Set.range j ⊆ Set.range i := by
      rintro _ ⟨y, rfl⟩
      exact ⟨(y : Completion D), hi y⟩
    have hx := closure_mono hr (hd x)
    rwa [hc.closure_eq] at hx
  have hc (b : B) : i (algebraMap B (Completion D) b) = algebraMap B H b := by
    change i ((algebraMap B D b : D) : Completion D) = algebraMap B H b
    rw [hi]
    rfl
  exact AlgEquiv.ofBijective ⟨i, hc⟩ ⟨hu.injective, hsurj⟩

/-- The comparison sends an element of the dense subfield to its image
under the ambient completion map. -/
@[simp] theorem completionClosureEquiv_coe (D : IntermediateField B M) (x : D) :
    (completionClosureEquiv D (x : Completion D) : Completion M) = (x : M) := by
  let : CompleteSpace (completionClosure D) := completeSpace_completionClosure D
  have hj := (isUniformInducing_inclusionToCompletionClosure D).uniformContinuous.continuous
  change (Completion.extensionHom (inclusionToCompletionClosure D) hj
    (x : Completion D) : Completion M) = (x : M)
  rw [Completion.extensionHom_coe]
  rfl

end CompletionComparison

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))


/-- The output of étale gluing and algebraization on the exterior in §3.
At the point of the patched cover given by the valuation, the exterior map
evaluates affine functions in the completed residue field. -/
def HasExteriorPoint (W : ValuationSubring (Ω F)) (E D : IntermediateField K₀ (Ω F)) : Prop :=
  letI := Valued.mk' W.valuation
  ∃ U : IntermediateField K₀ (Ω F), FiniteDimensional K₀ U ∧ D ≤ U ∧
    (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ x ∈ U, ∃ y ∈ D, V.valuation x = V.valuation y) ∧
    letI : Algebra K₀ (Completion U) :=
      ((algebraMap U (Completion U)).comp (algebraMap K₀ U)).toAlgebra
    ∃ (R₀ R : Type) (_ : CommRing R₀) (_ : IsDomain R₀) (_ : CommRing R) (_ : IsDomain R)
      (_ : Algebra R₀ K₀) (_ : IsFractionRing R₀ K₀) (_ : Algebra R E) (_ : IsFractionRing R E)
      (_ : Algebra R₀ R) (_ : Algebra R₀ E) (_ : IsScalarTower R₀ R E) (_ : IsScalarTower R₀ K₀ E)
      (f : R →+* Completion U),
      ∀ a : R₀, f (algebraMap R₀ R a) = algebraMap K₀ (Completion U) (algebraMap R₀ K₀ a)

/-- The point-transfer step in `lem:point-transfer` of *The p-adic section
conjecture*. Transport evaluation of affine functions at the exterior point
to the closed image of the completed function field. -/
theorem HasExteriorPoint.toPatchedEvaluation {W : ValuationSubring (Ω F)}
    {E D : IntermediateField K₀ (Ω F)} (h : HasExteriorPoint W E D) :
    HasPatchedEvaluation W E D := by
  let := Valued.mk' W.valuation
  obtain ⟨U, hfin, hDU, hunr, R₀, R, _, _, _, _, _, _, _, _, _, _, _, _, f, hf⟩ := h
  let : Algebra K₀ (Completion U) :=
    ((algebraMap U (Completion U)).comp (algebraMap K₀ U)).toAlgebra
  let : Algebra K₀ (Completion (Ω F)) :=
    ((algebraMap (Ω F) (Completion (Ω F))).comp (algebraMap K₀ (Ω F))).toAlgebra
  let e := completionClosureEquiv U
  refine ⟨U, hfin, hDU, hunr, R₀, R, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, e.toRingHom.comp f, fun a ↦ ?_⟩
  rw [RingHom.comp_apply, hf]
  exact e.commutes _

open scoped Pointwise in
/-- Point transfer in §3 (`lem:point-transfer`) of *The p-adic section conjecture*.
The equivariant map on geometric sheets sends the inclusion of the auxiliary
cover to a sheet defined over its completion at the chosen valuation. -/
theorem HasExteriorPoint.of_sheet_map [CharZero k]
    (W : ValuationSubring (Ω F)) (hr : IsCoatom W)
    (hn : ∃ u : K₀, algebraMap K₀ (Ω F) u ∉ W)
    (E D U : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ U]
    (hDU : D ≤ U)
    (hunr : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ x ∈ U, ∃ y ∈ D, V.valuation x = V.valuation y)
    (φ : (U →ₐ[K₀] Ω F) → (E →ₐ[K₀] Ω F))
    (hφ : ∀ σ ∈ ValuationSubring.decompositionSubgroup K₀ W, ∀ i : U →ₐ[K₀] Ω F,
      φ (σ.toAlgHom.comp i) = σ.toAlgHom.comp (φ i)) : HasExteriorPoint W E D := by
  let := Valued.mk' W.valuation
  let : Algebra K₀ (Completion (Ω F)) :=
    ((algebraMap (Ω F) (Completion (Ω F))).comp (algebraMap K₀ (Ω F))).toAlgebra
  let : Algebra K₀ (Completion U) :=
    ((algebraMap U (Completion U)).comp (algebraMap K₀ U)).toAlgebra
  obtain ⟨j, hj⟩ := exists_completion_embedding_of_sheet_map W hr hn E U φ hφ
  let f : E →ₐ[K₀] completionClosure U :=
    j.codRestrict (completionClosure U).toSubalgebra fun x ↦
      (mem_completionClosure_iff U _).mpr (hj x)
  let i := (completionClosureEquiv U).symm.toAlgHom.comp f
  refine ⟨U, inferInstance, hDU, hunr, K₀, E, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, i.toRingHom, fun a ↦ ?_⟩
  exact i.commutes a

end SectionConjecture.Phase2
