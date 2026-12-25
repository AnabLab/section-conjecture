import SectionConjecture.PartI.PointSectionSurj
import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.Standard.GeomFieldGalois
import SectionConjecture.Standard.GeometricPi1.ConstantField
import TauCeti.Topology.Algebra.Group.Profinite.FiniteQuotients

/-!
# Finite quotients of the geometric fundamental group and unramified covers

The finite continuous quotients of `Δ_X = ker (π₁(X) → G_K)` are the Galois groups of the finite
Galois extensions of `F K̄` in which no nontrivial automorphism fixes a place
(`isFiniteContinuousQuotient_ker_pi1Res_iff`).
-/

open TauCeti
open scoped Pointwise

noncomputable section

namespace SectionConjecture.Standard.GeometricPi1

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- Restriction to a finite normal extension has open kernel. -/
theorem isOpen_ker_restrictNormalHom {B N M : Type} [Field B] [Field N] [Field M] [Algebra B N]
    [Algebra B M] [Algebra N M] [IsScalarTower B N M] [FiniteDimensional B N] [Normal B N]
    [Normal B M] : IsOpen ((AlgEquiv.restrictNormalHom N : Gal(M/B) →* Gal(N/B)).ker :
      Set Gal(M/B)) := by
  let j : N →ₐ[B] M := IsScalarTower.toAlgHom B N M
  have : FiniteDimensional B j.fieldRange :=
    (AlgEquiv.ofInjectiveField j).toLinearEquiv.finiteDimensional
  have h : (AlgEquiv.restrictNormalHom N : Gal(M/B) →* Gal(N/B)).ker =
      j.fieldRange.fixingSubgroup := by
    ext σ
    rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro h _ ⟨x, rfl⟩
      have := AlgEquiv.restrictNormal_commutes σ N x
      rw [show σ.restrictNormal N = 1 from h] at this
      exact this.symm
    · intro h
      refine AlgEquiv.ext fun x ↦ (algebraMap N M).injective ?_
      exact (AlgEquiv.restrictNormal_commutes σ N x).trans (h _ ⟨x, rfl⟩)
  rw [h]
  exact j.fieldRange.fixingSubgroup_isOpen

/-- A homomorphism to a finite group, defined on `Gal(Ω/F K̄)` by a finite Galois extension of
`F K̄` in which no nontrivial automorphism fixes a place, kills the inertia kernel. -/
theorem restrictNormalHom_eq_one [CharZero K] [CharZero F] {N : Type} [Field N]
    [Algebra (geomField K F) N] [Algebra N (Ω F)] [IsScalarTower (geomField K F) N (Ω F)]
    [FiniteDimensional (geomField K F) N] [IsGalois (geomField K F) N]
    (hN : ∀ V : ValuationSubring N, V ≠ ⊤ →
      (∀ c : Kbar K F, algebraMap (geomField K F) N (algebraMap (Kbar K F) (geomField K F) c) ∈ V) →
      ∀ g : Gal(N/geomField K F), g • V = V → g = 1)
    (τ : Gal(Ω F/geomField K F)) (hτ : geomFieldGalToGeomPi1 K F τ = 1) :
    AlgEquiv.restrictNormalHom N τ = 1 := by
  have := isGalois_geomField K F
  let ρ : Gal(Ω F/geomField K F) →* Gal(N/geomField K F) := AlgEquiv.restrictNormalHom N
  let ι : Gal(Ω F/geomField K F) →* Gal(Ω F/F) :=
    (GeometricTower.base K F).fixingSubgroup.subtype.comp (geomFieldGalEquiv K F).toMonoidHom
  have hιi : Function.Injective ι :=
    Subtype.val_injective.comp (geomFieldGalEquiv K F).injective
  have hιc : Continuous ι := continuous_subtype_val.comp (continuous_geomFieldGalEquiv K F)
  let Z : Subgroup Gal(Ω F/F) := ρ.ker.map ι
  have hZ : IsClosed (Z : Set Gal(Ω F/F)) := by
    have h1 : IsClosed (ρ.ker : Set Gal(Ω F/geomField K F)) :=
      Subgroup.isClosed_of_isOpen _ isOpen_ker_restrictNormalHom
    exact (h1.isCompact.image hιc).isClosed
  have hle : inertiaKernel K F ≤ Z := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr fun σ hσ ↦ ?_) hZ
    obtain ⟨σ', hσ', hc⟩ := Group.mem_conjugatesOfSet_iff.mp hσ
    obtain ⟨a, ha⟩ := isConj_iff.mp hc
    have hσi : σ ∈ inertiaSet K F := ha ▸ inertiaSet_conj_mem a hσ'
    have hσk : (σ : Pi1 K F) ∈ (pi1Res K F).ker := inertiaKernel_le_ker_res
      (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hσi))
    let δ := (geomFieldGalEquiv K F).symm ⟨σ, (GeometricTower.fixing_base K F).ge hσk⟩
    have hδ : ι δ = σ := by simp [ι, δ]
    refine ⟨δ, ?_, hδ⟩
    obtain ⟨W, P, hWP, γ, hγ, hγσ⟩ := hσi
    have hγW : σ • W = W := hγσ ▸ γ.2
    refine hN (W.comap (algebraMap N (Ω F))) (fun htop ↦ ?_) (fun c ↦ ?_) (ρ δ) ?_
    · -- `W ∩ F` is the valuation ring of `P`, so `W` does not contain `F`.
      obtain ⟨z, hz⟩ := P.exists_ord_one
      have hz0 : z ≠ 0 := by rintro rfl; rw [P.ord_zero] at hz; exact zero_ne_one hz
      have h1 : algebraMap F (Ω F) z⁻¹ ∈ W := by
        have h2 : algebraMap (geomField K F) N ⟨algebraMap F (Ω F) z⁻¹,
            (GeometricTower.base K F).algebraMap_mem _⟩ ∈ W.comap (algebraMap N (Ω F)) :=
          htop ▸ ValuationSubring.mem_top _
        rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h2
        exact h2
      have h3 := P.ord_mul hz0 (inv_ne_zero hz0)
      rw [mul_inv_cancel₀ hz0, hz, ← map_one (algebraMap K F), P.ord_algebraMap] at h3
      rcases (hWP _).mp h1 with h | h
      · exact inv_ne_zero hz0 h
      · omega
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact coe_mem_of_liesOver hWP c
    · have hδW : ∀ y : Ω F, δ y ∈ W ↔ y ∈ W := by
        intro y
        have h1 : δ y = σ • y := geomFieldGalEquiv_symm_apply K F _ y
        rw [h1]
        nth_rw 1 [← hγW]
        exact ValuationSubring.smul_mem_pointwise_smul_iff
      ext y
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
        ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← hδW]
      have h2 := AlgEquiv.restrictNormal_commutes δ N ((ρ δ)⁻¹ y)
      rw [← h2]
      change algebraMap N (Ω F) (ρ δ ((ρ δ)⁻¹ y)) ∈ W ↔ _
      rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  have h1 : ι τ ∈ inertiaKernel K F :=
    (QuotientGroup.eq_one_iff (ι τ)).mp (congrArg Subtype.val hτ)
  obtain ⟨τ', hτ', h2⟩ := hle h1
  exact hιi h2 ▸ hτ'

/-- **Finite quotients of `Δ_X`.** A finite group is a continuous quotient of `Δ_X` if and only if
it is the group of an unramified Galois extension of `F K̄`. -/
theorem isFiniteContinuousQuotient_ker_pi1Res_iff [CharZero K] (hF : IsCurveFunctionField K F)
    (Q : Type) [Group Q] :
    IsFiniteContinuousQuotient (pi1Res K F).ker Q ↔
      IsUnramifiedQuotient (Kbar K F) (geomField K F) Q := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := isGalois_geomField K F
  constructor
  · -- The fixed field of the kernel of `Gal(Ω/F K̄) → Q`.
    rintro ⟨_, f, hf, hopenf⟩
    let q : Gal(Ω F / geomField K F) →* Q := f.comp (geomFieldGalToGeomPi1 K F)
    have hq : Function.Surjective q := hf.comp (geomFieldGalToGeomPi1_surjective K F)
    have hopen : IsOpen (q.ker : Set Gal(Ω F / geomField K F)) :=
      hopenf.preimage (continuous_geomFieldGalToGeomPi1 K F)
    let H : ClosedSubgroup Gal(Ω F / geomField K F) :=
      ⟨q.ker, Subgroup.isClosed_of_isOpen _ hopen⟩
    have : H.toSubgroup.Normal := q.normal_ker
    have hH : (IntermediateField.fixedField H.toSubgroup).fixingSubgroup = H.toSubgroup :=
      InfiniteGalois.fixingSubgroup_fixedField H
    have hfin : FiniteDimensional (geomField K F) (IntermediateField.fixedField H.toSubgroup) :=
      (InfiniteGalois.isOpen_iff_finite _).mp (by rw [hH]; exact hopen)
    let e := QuotientGroup.quotientKerEquivOfSurjective q hq
    refine ⟨IntermediateField.fixedField H.toSubgroup, inferInstance, inferInstance, hfin,
      inferInstance, ⟨((InfiniteGalois.normalAutEquivQuotient H).symm.trans e :)⟩,
      eq_one_of_valuation_stabilizer_of_inertiaSet hF _ fun g hg x hx ↦ ?_⟩
    have hgI : g ∈ inertiaKernel K F :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hg)
    have hgK : (g : Pi1 K F) ∈ (pi1Res K F).ker := inertiaKernel_le_ker_res hgI
    let τ := (geomFieldGalEquiv K F).symm ⟨g, (GeometricTower.fixing_base K F).ge hgK⟩
    have h1 : geomFieldGalToGeomPi1 K F τ = 1 :=
      (geomFieldGalToGeomPi1_symm_apply K F g hgK).trans
        (Subtype.ext ((QuotientGroup.eq_one_iff g).mpr hgI))
    have hτ : τ ∈ H.toSubgroup := by
      change f (geomFieldGalToGeomPi1 K F τ) = 1
      rw [h1, map_one]
    exact (geomFieldGalEquiv_symm_apply K F _ x).symm.trans
      ((IntermediateField.mem_fixedField_iff _ _).mp hx τ hτ)
  · rintro ⟨N, _, _, _, _, ⟨e⟩, hN⟩
    refine IsFiniteContinuousQuotient.of_mulEquiv ?_ e
    have : IsAlgClosed (Ω F) := IsAlgClosure.isAlgClosed F
    have : Module.IsTorsionFree (geomField K F) (Ω F) :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr (geomField K F).val.injective
    let j : N →ₐ[geomField K F] Ω F := IsAlgClosed.lift
    let := j.toRingHom.toAlgebra
    have : IsScalarTower (geomField K F) N (Ω F) := .of_algebraMap_eq fun x ↦ (j.commutes x).symm
    let ρ : Gal(Ω F/geomField K F) →* Gal(N/geomField K F) := AlgEquiv.restrictNormalHom N
    let π := geomFieldGalToGeomPi1 K F
    have hπ : Function.Surjective π := geomFieldGalToGeomPi1_surjective K F
    have hker : π.ker ≤ ρ.ker := fun τ hτ ↦ restrictNormalHom_eq_one hN τ hτ
    let f : (pi1Res K F).ker →* Gal(N/geomField K F) := π.liftOfSurjective hπ ⟨ρ, hker⟩
    have hf : f.comp π = ρ := MonoidHom.liftOfRightInverse_comp _ _ _ _
    refine ⟨inferInstance, f, fun g ↦ ?_, ?_⟩
    · obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (Ω F) g
      exact ⟨π σ, (DFunLike.congr_fun hf σ).trans hσ⟩
    · have : IsClosed (inertiaKernel K F : Set Gal(Ω F/F)) :=
        Subgroup.isClosed_topologicalClosure _
      have : T2Space (Pi1 K F) := inferInstance
      have hq : Topology.IsQuotientMap π :=
        (continuous_geomFieldGalToGeomPi1 K F).isClosedMap.isQuotientMap
          (continuous_geomFieldGalToGeomPi1 K F) hπ
      rw [← hq.isOpen_preimage]
      have : π ⁻¹' (f.ker : Set (pi1Res K F).ker) = (ρ.ker : Set Gal(Ω F/geomField K F)) := by
        ext σ
        change f (π σ) = 1 ↔ ρ σ = 1
        rw [← hf]; rfl
      rw [this]
      exact isOpen_ker_restrictNormalHom

end SectionConjecture.Standard.GeometricPi1
