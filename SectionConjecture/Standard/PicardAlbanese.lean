import SectionConjecture.Standard.PointedAlbanese
import SectionConjecture.Standard.AlbaneseBridge
import SectionConjecture.Standard.IsogenyFactor
import SectionConjecture.AbelianVarieties.GoodReductionHom
import SectionConjecture.Foundations.LogHom

/-!
# Comparing the dimensions of the Albanese and Picard varieties

Both the given Albanese and the dual of the reduced Picard variety have the
pointed universal property. A surjective comparison to the reduced Picard
variety is therefore an isogeny.
-/

namespace SectionConjecture.JacobianExistence

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open TauCeti.AlgebraicGeometry
open LogBound.Vertical (base model model_abVar points)

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra K k]

/-- The MixedTate group attached to a TauCeti model recovers the original group. -/
private theorem model_asTC {J : AGp (Sp k)} (hJ : J.AbVar) : model (ofTC (asTC hJ)) = J := by
  change AGp.fromCommOver J.over = J
  exact AGp.fromCommOver_over J

/-- The dimension of a pointed Albanese variety equals that of the abelian part of Pic⁰,
by identifying the Albanese with the dual of the abelian part. -/
private theorem dim_le_of_isAlbanese {X : SmoothProjCurve K} {A : AbelianVariety k}
    {q : star k ⟶ X.sftBaseChange k} {a : PicCore.over (X.sftBaseChange k) ⟶ A.toOver}
    (ha : AbelianVariety.IsAlbanese (toOver q) a) {D C : AGp (Sp k)} {i : C ⟶ D}
    {P : Lines (X.sftBaseChange k) (PicCore.over D.alg)}
    (r : RepresentsZero (X.sftBaseChange k) q D P) (hi : IsAbPart i) :
    (model (ofTC A)).dim ≤ (model (ofTC (asTC hi.ab))).dim := by
  obtain ⟨J, Q, hQ⟩ := DualTheory.exists_dual hi.ab
  let B := asTC hQ.right
  have hB : model (ofTC B) = J := model_asTC hQ.right
  have hQ' : ∃ Q' : Bi C (model (ofTC B)), IsDual C (model (ofTC B)) Q' := by
    rw [hB]
    exact ⟨Q, hQ⟩
  obtain ⟨_, hQ'⟩ := hQ'
  obtain ⟨b, hb, _, hu⟩ := pointed_albanese_with_family r hi hQ'
  have hal := isAlbanese_of_pointed (X := X) (toOver q) B b hb hu
  have hdim := AbelianVariety.dim_eq_of_iso (ha.uniqueUpToIso hal)
  change topologicalKrullDim (model (ofTC A)).alg.X =
    topologicalKrullDim (model (ofTC B)).alg.X at hdim
  rw [(model_abVar (ofTC A)).toGood.topologicalKrullDim,
    (model_abVar (ofTC B)).toGood.topologicalKrullDim, hB, hQ.dim] at hdim
  rw [model_asTC hi.ab]
  exact_mod_cast hdim.le

/-- A surjective homomorphism from a pointed Albanese variety to the abelian part of its
Picard scheme has kernel on rational points killed by a positive integer. -/
theorem exists_nsmul_ker_of_surjective_isAlbanese [IsAlgClosed k]
    {X : SmoothProjCurve K} {A : AbelianVariety k}
    {q : star k ⟶ X.sftBaseChange k} {a : PicCore.over (X.sftBaseChange k) ⟶ A.toOver}
    (ha : AbelianVariety.IsAlbanese (toOver q) a) {D C : AGp (Sp k)} {i : C ⟶ D}
    {P : Lines (X.sftBaseChange k) (PicCore.over D.alg)}
    (r : RepresentsZero (X.sftBaseChange k) q D P) (hi : IsAbPart i)
    (j : A ⟶ asTC hi.ab) (hj : Function.Surjective (AV.homPoint (ofTCHom j) k)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x : (ofTC A).Point k, AV.homPoint (ofTCHom j) k x = 0 →
      n • x = 0 := by
  obtain ⟨f, hf⟩ := exists_agpHom j
  have hs : Surjective f.alg.hom := by
    rw [← AGp.asOver_left, hf]
    exact Standard.IsogenyFactor.surjective_of_points
      (f := AV.homPoint (ofTCHom j) k) (fun _ ↦ rfl) hj
  have hisog := IsogenyTheory.of_surjective (model_abVar (ofTC A))
    (model_abVar (ofTC (asTC hi.ab))) f hs (dim_le_of_isAlbanese ha r hi)
  obtain ⟨n, g, hn, hfg, _⟩ := IsogenyTheory.quasiInv hisog
  refine ⟨n, hn, fun x hx ↦ ?_⟩
  have he : f.pt (base k k) (points (ofTC A) k x) =
      points (ofTC (asTC hi.ab)) k (AV.homPoint (ofTCHom j) k x) := by
    change f.pt (base k k) ((model (ofTC A)).evalOver (base k k) (Additive.toMul x)) =
      (model (ofTC (asTC hi.ab))).evalOver (base k k) (Additive.toMul (AV.homPoint (ofTCHom j) k x))
    rw [← AGp.evalOver_asOver, hf]
    rfl
  have h := AGp.congr_pt hfg (points (ofTC A) k x)
  rw [AGp.comp_pt, AddMonoidHom.comp_apply, he, hx, map_zero, map_zero,
    AGp.nsmul_pt, AGp.id_pt, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply] at h
  apply (points (ofTC A) k).injective
  rw [map_nsmul, map_zero, ← h]


end
end SectionConjecture.JacobianExistence
