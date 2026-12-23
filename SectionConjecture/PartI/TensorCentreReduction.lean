import SectionConjecture.PartI.ConstantCentre
import SectionConjecture.PartI.TensorCentre

/-!
# The two specializations of the generic point

Evaluate the centre at the diagonal and at a place above a rational base point.
This supports the Abel tests in Lemma 9.3 (`lem:fibre`).
-/

namespace SectionConjecture.ConstantExtension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV
open scoped TensorProduct

noncomputable section

/-- The rational point of the base change represented on the canonical scalar-field
spectrum in the over category. -/
def _root_.SectionConjecture.SmoothProjCurve.liftCentre
    {K k : Type} [Field K] [Field k] [Algebra K k] (X : SmoothProjCurve K)
    (y : spec K k ⟶ X.toOver) : spec k k ⟶ (X.baseChangeModel k).toOver :=
  Over.homMk (baseChangePoint (AlgHom.id K k) y) (by
    change baseChangePoint (AlgHom.id K k) y ≫
      pullback.snd X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K k))) =
        (spec k k).hom
    rw [baseChangePoint, pullback.lift_snd, specMap_id, Over.id_left]
    simp only [SAV.spec, Over.mk_hom, Over.mk_left, Algebra.algebraMap_self,
      CommRingCat.ofHom_id, Spec.map_id])

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k]
  [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
  [IsFractionRing (k ⊗[K] E) L] [IsAlgClosed k]

set_option maxHeartbeats 400000 in
omit [IsFractionRing (k ⊗[K] E) L] in
/-- A valuative lift with specified reduction identifies the chosen centre of its place. -/
theorem tensorCentre_eq_of_reduction {X : SmoothProjCurve K}
    (η : spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L)
    (y : spec K k ⟶ X.toOver) (m : Spec (.of R.integers) ⟶ (X.baseChange k).left)
    (hm : Spec.map (CommRingCat.ofHom (algebraMap R.integers L)) ≫ m =
      (tensorGenericPoint (k := k) (L := L) η).left)
    (hy : m (IsLocalRing.closedPoint R.integers) =
      baseChangePoint (AlgHom.id K k) y (IsLocalRing.closedPoint k)) :
    tensorCentre η hL R = y := by
  obtain ⟨l, hl, hcentre⟩ := tensorCentre_realizes η hL R
  let Y := X.baseChangeModel k
  have : (X.baseChange k).left.IsSeparated := by
    change Y.toOver.left.IsSeparated
    exact ⟨by
      rw [← Limits.terminal.comp_from Y.toOver.hom]
      infer_instance⟩
  let i := CommRingCat.ofHom (algebraMap R.integers L)
  have : IsDominant (Spec.map i) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap R.integers L)).mpr ?_⟩
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R.integers L)]
    exact bot_le
  have hlm : l = m := ext_of_isDominant (Spec.map i) (hl.trans hm.symm)
  rw [← hlm] at hy
  rw [SmoothProjCurve.rationalPointOfSpec_left] at hcentre
  have e := eq_of_same_centre (a := X.liftCentre (tensorCentre η hL R)) (b := X.liftCentre y)
    (hcentre.symm.trans hy)
  have h := congrArg (fun p : spec k k ⟶ (X.baseChangeModel k).toOver ↦ p.left ≫
    pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K k)))) e
  ext1
  change baseChangePoint (AlgHom.id K k) (tensorCentre η hL R) ≫
      pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K k))) =
    baseChangePoint (AlgHom.id K k) y ≫
      pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K k))) at h
  simpa only [baseChangePoint, pullback.lift_fst] using h

omit [IsFractionRing (k ⊗[K] E) L] in
/-- At the diagonal place, reduction of the base-changed generic point gives the
original point induced by the diagonal embedding. -/
theorem tensorCentre_diagonal {X : SmoothProjCurve K} (η : spec K E ⟶ X.toOver)
    (hL : TauCeti.IsFunctionField k L) (j : E →ₐ[K] k) (P : TauCeti.Place k L)
    (hP : IsDiagonal j P) : tensorCentre η hL P = specMap j ≫ η := by
  obtain ⟨m, hm, hy⟩ := exists_diagonal_centre_lift hL η j P hP
  exact tensorCentre_eq_of_reduction η hL P _ m hm hy

/-- A rational point of the original curve gives a place with the prescribed
centre fixed by automorphisms of the constants and nontrivial on the original field. -/
theorem exists_tensorCentre_constant (X : SmoothProjCurve K) (η : spec K E ⟶ X.toOver)
    (hL : TauCeti.IsFunctionField k L) (hflat : Flat η.left) (hmono : Mono η.left)
    (a : spec K K ⟶ X.toOver) :
    ∃ Q : TauCeti.Place k L,
      (∃ x : E, 0 < Q.ord (inc (K := K) k L x)) ∧
      (∀ σ : k ≃ₐ[K] k, TauCeti.Place.equivOfRingEquiv σ.toRingEquiv
        (extendConstants (E := E) (L := L) σ) (extendConstants_algebraMap_const σ) Q = Q) ∧
      tensorCentre η hL Q = specMap (Algebra.ofId K k) ≫ a := by
  obtain ⟨Q, m, hx, hσ, hm, hy⟩ := exists_constant_centre_lift hL X η hflat hmono a
  exact ⟨Q, hx, hσ, tensorCentre_eq_of_reduction η hL Q _ m hm hy⟩

end
end SectionConjecture.ConstantExtension
