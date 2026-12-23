import SectionConjecture.Curves.ModelPlaces
import SectionConjecture.PartI.DiagonalPlace
import SectionConjecture.PartI.GenericAbel
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# The diagonal centre

Extend the generic point across a tensor product and specialize at the diagonal place.
This supports the Abel tests in Lemma 9.3 (`lem:fibre`).
-/

namespace SectionConjecture.ConstantExtension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV
open scoped TensorProduct

noncomputable section

section Tensor

variable {K E k : Type} [Field K] [CommRing E] [Algebra K E] [Field k] [Algebra K k]

/-- The extension of a scheme morphism along the extension of constants. -/
def tensorToBaseChange {Y : Over (Spec (.of K))} (η : spec K E ⟶ Y) :
    Spec (.of (k ⊗[K] E)) ⟶ ((baseChangeOver K k).obj Y).left :=
  (pullbackSpecIso K k E).inv ≫
    (pullbackSymmetry (spec K k).hom (spec K E).hom).hom ≫
    ((baseChangeOver K k).map η).left

/-- The projection of the tensor morphism to the new ground field is induced by the
left tensor inclusion. -/
theorem tensorToBaseChange_over {Y : Over (Spec (.of K))} (η : spec K E ⟶ Y) :
    tensorToBaseChange (k := k) η ≫ ((baseChangeOver K k).obj Y).hom =
      (spec k (k ⊗[K] E)).hom := by
  change tensorToBaseChange η ≫ pullback.snd Y.hom
    (Spec.map (CommRingCat.ofHom (algebraMap K k))) = _
  simp only [tensorToBaseChange, Over.pullback_map_left, Category.assoc, pullback.lift_snd,
    SAV.spec, Over.mk_hom, pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst']

/-- Evaluation on the tensor product gives the geometric point induced by the
specified evaluation on the original ring. -/
theorem tensorToBaseChange_eval {Y : Over (Spec (.of K))}
    (η : spec K E ⟶ Y) (j : E →ₐ[K] k) :
    let ev := Algebra.TensorProduct.lift (AlgHom.id k k) j (fun _ _ ↦ mul_comm _ _)
    Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ tensorToBaseChange η =
      baseChangePoint (AlgHom.id K k) (specMap j ≫ η) := by
  intro ev
  apply pullback.hom_ext
  · simp only [tensorToBaseChange, baseChangePoint, Over.pullback_map_left,
      Category.assoc, pullback.lift_fst, SAV.spec, Over.mk_hom,
      pullbackSymmetry_hom_comp_fst_assoc, pullbackSpecIso_inv_snd_assoc, Over.comp_left]
    rw [← Spec.map_comp_assoc]
    apply congrArg (fun g : Spec (.of k) ⟶ Spec (.of E) ↦ g ≫ η.left)
    apply congrArg Spec.map
    ext x
    change ev ((1 : k) ⊗ₜ[K] x) = j x
    exact (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (one_mul _)
  · simp only [tensorToBaseChange, baseChangePoint, Over.pullback_map_left,
      Category.assoc, pullback.lift_snd, SAV.spec, Over.mk_hom,
      pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst', specMap_id,
      Over.id_left, Over.mk_left]
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    ext a
    exact ev.commutes a

end Tensor

section Generic

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k]
  [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
  [IsFractionRing (k ⊗[K] E) L]

/-- The generic morphism of the base-changed model over the fraction field of the
tensor product. -/
def tensorGenericPoint {Y : Over (Spec (.of K))} (η : spec K E ⟶ Y) :
    spec k L ⟶ (baseChangeOver K k).obj Y :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap (k ⊗[K] E) L)) ≫ tensorToBaseChange η) (by
    rw [Category.assoc, tensorToBaseChange_over]
    change Spec.map (CommRingCat.ofHom (algebraMap (k ⊗[K] E) L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] E))) =
      Spec.map (CommRingCat.ofHom (algebraMap k L))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])

/-- Flatness of the original generic morphism is preserved after extending the
constants and passing to the fraction field. -/
theorem tensorGenericPoint_flat {Y : Over (Spec (.of K))} (η : spec K E ⟶ Y)
    (hη : Flat η.left) : Flat (tensorGenericPoint (k := k) (L := L) η).left := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap (k ⊗[K] E) L))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat L (nonZeroDivisors (k ⊗[K] E))))
  have : Flat (((baseChangeOver K k).map η).left) :=
    MorphismProperty.overPullbackMap (P := @Flat) (spec K k).hom η hη
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap (k ⊗[K] E) L)) ≫
    (pullbackSpecIso K k E).inv ≫
    (pullbackSymmetry (spec K k).hom (spec K E).hom).hom ≫
    ((baseChangeOver K k).map η).left)
  infer_instance

/-- The base-changed generic morphism is a monomorphism, since localization is a
preimmersion and pullback preserves monomorphisms. -/
theorem tensorGenericPoint_mono {Y : Over (Spec (.of K))} (η : spec K E ⟶ Y)
    (hη : Mono η.left) : Mono (tensorGenericPoint (k := k) (L := L) η).left := by
  have : IsPreimmersion (Spec.map (CommRingCat.ofHom (algebraMap (k ⊗[K] E) L))) :=
    IsPreimmersion.of_isLocalization (nonZeroDivisors (k ⊗[K] E))
  have : Mono (((baseChangeOver K k).map η).left) :=
    MorphismProperty.overPullbackMap (P := MorphismProperty.monomorphisms Scheme)
      (spec K k).hom η hη
  change Mono (Spec.map (CommRingCat.ofHom (algebraMap (k ⊗[K] E) L)) ≫
    (pullbackSpecIso K k E).inv ≫
    (pullbackSymmetry (spec K k).hom (spec K E).hom).hom ≫
    ((baseChangeOver K k).map η).left)
  infer_instance

private def diagonalLift {j : E →ₐ[K] k} {P : TauCeti.Place k L} (hP : IsDiagonal j P) :
    (k ⊗[K] E) →+* P.integers :=
  (algebraMap (k ⊗[K] E) L).codRestrict P.integers.toSubring hP.mem_integers

omit [IsFractionRing (k ⊗[K] E) L] in
/-- A diagonal valuation lifts the generic morphism to its valuation ring. The centre
of this lift is the geometric point given by the tensor evaluation. -/
theorem exists_diagonal_centre_lift [IsAlgClosed k]
    (hL : TauCeti.IsFunctionField k L) {Y : Over (Spec (.of K))}
    (η : spec K E ⟶ Y) (j : E →ₐ[K] k) (P : TauCeti.Place k L) (hP : IsDiagonal j P) :
    ∃ l : Spec (.of P.integers) ⟶ ((baseChangeOver K k).obj Y).left,
      Spec.map (CommRingCat.ofHom (algebraMap P.integers L)) ≫ l =
        (tensorGenericPoint (k := k) (L := L) η).left ∧
      l (IsLocalRing.closedPoint P.integers) =
        baseChangePoint (AlgHom.id K k) (specMap j ≫ η) (IsLocalRing.closedPoint k) := by
  let u := diagonalLift hP
  refine ⟨Spec.map (CommRingCat.ofHom u) ≫ tensorToBaseChange η, ?_, ?_⟩
  · change Spec.map (CommRingCat.ofHom (algebraMap P.integers L)) ≫
      Spec.map (CommRingCat.ofHom u) ≫ tensorToBaseChange η =
      Spec.map (CommRingCat.ofHom (algebraMap (k ⊗[K] E) L)) ≫ tensorToBaseChange η
    rw [← Spec.map_comp_assoc]
    rfl
  · let e := P.residueFieldEquivOfDegreeEqOne (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hL)
    let r : P.integers →ₐ[k] k :=
      e.symm.toAlgHom.comp (IsScalarTower.toAlgHom k P.integers P.ResidueField)
    have hcomp : CommRingCat.ofHom u ≫ CommRingCat.ofHom r.toRingHom =
        CommRingCat.ofHom (diagEval j).toRingHom := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      change e.symm (algebraMap P.integers P.ResidueField ⟨_, hP.mem_integers z⟩) =
        diagEval j z
      rw [IsLocalRing.ResidueField.algebraMap_eq, hP.residue_eq]
      exact e.symm.commutes _
    have hl : IsLocalHom r.toRingHom :=
      IsLocalHom.of_surjective _ (fun x ↦ ⟨algebraMap k P.integers x, r.commutes x⟩)
    have hdiag : Spec.map (CommRingCat.ofHom r.toRingHom) ≫
        Spec.map (CommRingCat.ofHom u) ≫ tensorToBaseChange η =
          baseChangePoint (AlgHom.id K k) (specMap j ≫ η) := by
      rw [← Spec.map_comp_assoc, hcomp]
      exact tensorToBaseChange_eval η j
    have hc := Spec_closedPoint (f := CommRingCat.ofHom r.toRingHom)
    have he := congrArg (fun g : Spec (.of k) ⟶ ((baseChangeOver K k).obj Y).left ↦
      g (IsLocalRing.closedPoint k)) hdiag
    change (Spec.map (CommRingCat.ofHom u) ≫ tensorToBaseChange η)
        (Spec.map (CommRingCat.ofHom r.toRingHom) (IsLocalRing.closedPoint k)) = _ at he
    rwa [hc] at he

end Generic

/-- The smooth proper curve obtained by extending the ground field. -/
def _root_.SectionConjecture.SmoothProjCurve.baseChangeModel
    {K : Type} [Field K] (X : SmoothProjCurve K) (k : Type) [Field k] [Algebra K k] :
    SmoothProjCurve k := by
  let Y := X.baseChange k
  let s := (spec K k).hom
  have : Smooth Y.hom := by
    change Smooth (pullback.snd X.toOver.hom s)
    infer_instance
  have : IsProper Y.hom := by
    change IsProper (pullback.snd X.toOver.hom s)
    infer_instance
  have : GeometricallyIntegral Y.hom := by
    change GeometricallyIntegral (pullback.snd X.toOver.hom s)
    infer_instance
  have : IsIntegral Y.left := GeometricallyIntegral.isIntegral_of_subsingleton Y.hom
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have hdim : topologicalKrullDim Y.left = 1 := by
    obtain ⟨z⟩ : Nonempty Y.left := inferInstance
    have hr := Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback X.toOver.hom s) z
    exact (Y.hom.rdim_eq_dim z).symm.trans
      ((congrArg (fun n : ℕ ↦ (n : WithBot ℕ∞)) hr).trans
        ((X.toOver.hom.rdim_eq_dim ((pullback.fst X.toOver.hom s) z)).trans X.dim_eq_one))
  exact ⟨Y, hdim⟩

end

end SectionConjecture.ConstantExtension
