import SectionConjecture.PartI.SplitField.Action
import SectionConjecture.PartI.JetSchemes.Genus
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus

/-!
# Auxiliary results for `Standard/CompactTypeJacobian.lean`

* `hom_baseChange_baseChange_comp_avTowerIso_hom`: base change of a homomorphism along `K ⊆ Ω`
  in two steps and in one step agree under `(A_K)_Ω ≅ A_Ω`.
* `isIso_sch_hom_of_dimNat_eq_zero`: an abelian variety of dimension zero is a point.
* `dimNat_eq_zero_of_genus_eq_zero`: a curve whose function field has genus `0` has a Jacobian of
  dimension `0`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace SectionConjecture.Standard

/-- Base change of a homomorphism `f` along `k ⊆ K ⊆ Ω`, in two steps or in one, agree under the
isomorphism `(A_K)_Ω ≅ A_Ω`. -/
theorem hom_baseChange_baseChange_comp_avTowerIso_hom {k K Ω : Type} [Field k] [Field K]
    [Field Ω] [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    {A : AbelianVariety k} (f : A ⟶ A) :
    AbelianVariety.Hom.baseChange (AbelianVariety.Hom.baseChange f K) Ω ≫
        (avTowerIso K Ω A).hom =
      (avTowerIso K Ω A).hom ≫ AbelianVariety.Hom.baseChange f Ω := by
  apply AbelianVariety.Hom.toOverHom_injective
  simp only [AbelianVariety.Hom.toOverHom_comp, AbelianVariety.Hom.toOverHom_baseChange,
    toOverHom_avTowerIso_hom]
  exact towerIso_hom_naturality (AbelianVariety.Hom.toOverHom f)

/-- **An abelian variety of dimension zero is a point**: its structure morphism is an
isomorphism. The underlying scheme is integral of dimension zero, so it has a single point, and
the zero section is a surjective closed immersion into a reduced scheme. -/
theorem isIso_sch_hom_of_dimNat_eq_zero {K : Type} [Field K] (A : SAV.AbVar K)
    (hA : A.dimNat = 0) : IsIso A.sch.hom := by
  have hdim : A.dim = 0 := by
    have ht := A.toTC.finrank_tangentSpace_eq_dim
    have hn : Module.finrank K A.toTC.TangentSpace = 0 := by
      simpa only [SAV.AbVar.dimNat, ← ht, WithBot.unbotD_natCast, ENat.toNat_natCast] using hA
    change A.toTC.dim = 0
    rw [← ht, hn, Nat.cast_zero]
  have hB : topologicalKrullDim A.sch.left ≤ 0 := hdim.le
  have : IsIntegral A.sch.left := A.toTC.isIntegral
  have hgen (x : A.sch.left) : IsGenericPoint x Set.univ := by
    let C : TopologicalSpace.IrreducibleCloseds A.sch.left :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    let U : TopologicalSpace.IrreducibleCloseds A.sch.left :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
    have hC : IsMax C := Order.krullDim_nonpos_iff_forall_isMax.mp hB C
    exact (Set.subset_univ _).antisymm (hC (show C ≤ U from Set.subset_univ _))
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hs := A.toTC.zeroSection_comp_toOver_hom
  have : IsClosedImmersion A.toTC.zeroSection := isClosedImmersion_of_comp_eq_id _ _ hs
  have : Surjective A.toTC.zeroSection :=
    ⟨fun x ↦ ⟨IsLocalRing.closedPoint K, (hgen _).eq (hgen x)⟩⟩
  have : IsIso A.toTC.zeroSection := isIso_of_isClosedImmersion_of_surjective _
  have : IsIso (A.toTC.zeroSection ≫ A.sch.hom) := by
    rw [show A.toTC.zeroSection ≫ A.sch.hom = 𝟙 _ from hs]
    infer_instance
  exact IsIso.of_isIso_comp_left A.toTC.zeroSection A.sch.hom

/-- **A curve of genus `0` has a Jacobian of dimension `0`.** The dimension of the Jacobian is at
most `dim H¹(X, 𝒪_X)` (`JacobianGenus.dimNat_le_hOne_of_point`, at the point of `X` over its
function field given by the generic point), which is the genus. -/
theorem dimNat_eq_zero_of_genus_eq_zero {K E : Type} [Field K] [Field E] [Algebra K E]
    (hE : IsCurveFunctionField K E) (X : SmoothProjCurve K) (𝒥 : X.AbelJacobiSystem)
    (η : SAV.spec K E ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (h0 : TauCeti.genus K E = 0) : (ofTC 𝒥.J).dimNat = 0 := by
  let z : X.Point E := Over.homMk (pullback.lift η.left (𝟙 _) (by simp [Over.w η]))
    (pullback.lift_snd _ _ _)
  have h := JacobianGenus.dimNat_le_hOne_of_point X 𝒥.toJacobianData z
  have hg : X.toSFT.X.𝒪.self.h X.toSFT.π 1 = genus K E :=
    (JacobianGenus.h_eq_finrank_cohomology X.toSFT.X K X.toSFT.π 1).trans
      (JacobianGenus.finrank_cohomology_one_eq_genus hE X η hη)
  rw [JacobianGenus.h_sftBaseChange, hg, genus_eq_tauCeti, h0] at h
  exact Nat.le_zero.mp h

end SectionConjecture.Standard
