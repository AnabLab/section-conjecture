import SectionConjecture.Standard.IdeleClassFormation.AbsoluteSum
import SectionConjecture.Standard.IdeleClassFormation.SupportedIdeles

/-!
# The invariant on classes coming from S-idèles

Extend by one away from S and evaluate by the absolute sum formula. The finite
places outside S then contribute zero. For classes killed by an odd integer
the infinite terms vanish too.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory Abelian NumberField IsDedekindDomain PartI DiscreteMod TauCeti
  TauCeti.ContCohomology TauCeti.ClassFieldTheory

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- The comparison in degree two commutes with equivariant coefficient maps. -/
theorem DiscreteMod.extToExplicitTwo_coeff {N : Type} [AddCommGroup N] [TopologicalSpace N]
    [DiscreteTopology N] [DistribMulAction G N] [ContinuousSMul G N]
    (c : ExtComparison G) (f : M →+[G] N) (x : Ext (trivialZ G) (DiscreteMod.of G M) 2) :
    extToExplicitTwo N c (x.comp (Ext.mk₀ (DiscreteMod.ofHom f)) (add_zero 2)) =
      explicitCoeff2 G M f continuous_of_discreteTopology (extToExplicitTwo M c x) := by
  change (explicitH2AddEquivContinuousCohomology G N).symm
    (c.iso 2 N (x.comp (Ext.mk₀ (DiscreteMod.ofHom f)) (add_zero 2))) = _
  rw [c.iso_comp_mk₀, AddEquiv.symm_apply_eq]
  have h := explicitH2AddEquivContinuousCohomology_coeffMap G M N f (extToExplicitTwo M c x)
  simp only [extToExplicitTwo, AddEquiv.trans_apply, AddEquiv.apply_symm_apply] at h
  exact h

omit [CompactSpace G] in
private theorem invTop_of_section {A B C : DiscreteMod G} (f : A ⟶ B) (g : B ⟶ A)
    (h : f ≫ g = 𝟙 A) (i : A ⟶ C) (inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ))
    (x : Ext (trivialZ G) A 2) :
    invTop inv (x.comp (Ext.mk₀ i) (add_zero 2)) =
      invTop inv (((x.comp (Ext.mk₀ f) (add_zero 2)).comp (Ext.mk₀ g) (add_zero 2)).comp
        (Ext.mk₀ i) (add_zero 2)) := by
  rw [Ext.comp_assoc_of_second_deg_zero x, Ext.mk₀_comp_mk₀, h, Ext.comp_mk₀_id]

end

variable (K : Type) [Field K] [NumberField K] (S : Finset ℕ)
local notation "Γ" => AbsoluteGaloisGroup K
local notation "G" => GalS K (SeparableClosure K) S
local notation "Nₛ" => ramKernel K (SeparableClosure K) S
local notation "T" => placesAboveS K S
local notation "J" => ClassFieldTheory.IdeleCoeff K
local notation "B" => restrictedIdeles (S : Set ℕ) T
local notation "Jₛ" => FixedPoints.addSubgroup Nₛ (IdeleCoeff (SeparableClosure K) S)
local notation "Y" => idelesS K (SeparableClosure K) S

private def supportedLift : Y ⟶ (restrictedSequence K S).X₂ :=
  have := continuousSMul_quotient_fixedPoints_addSubgroup Nₛ (IdeleCoeff (SeparableClosure K) S)
  DiscreteMod.ofHom (extendIdelesS K S)

private theorem supportedLift_section :
    supportedLift K S ≫ (projectionSequence K S).g = 𝟙 Y := by
  apply (DiscreteMod.smooth G).ι.map_injective
  ext x
  exact restrictedProjection_extendIdelesS K S x

private theorem invTop_lift (c : ExtComparison G) (x : Ext (trivialZ G) Y 2) :
    invTop (ideleClassesSInvariant K S)
      (x.comp (Ext.mk₀ (ideleShortComplexS K (SeparableClosure K) S).g) (add_zero 2)) =
      sumLocalInv K (ideleLocalization K (absoluteIdeleMap K S
        (extToExplicitTwo B c (x.comp (Ext.mk₀ (supportedLift K S)) (add_zero 2))))) := by
  exact (invTop_of_section (supportedLift K S) (projectionSequence K S).g
    (supportedLift_section K S) (ideleShortComplexS K (SeparableClosure K) S).g
    (ideleClassesSInvariant K S) x).trans
      (invTop_ideleClassesSInvariant_projection K S c
        (x.comp (Ext.mk₀ (supportedLift K S)) (add_zero 2)))

variable [ContinuousSMul (GalS K (SeparableClosure K) S)
  (FixedPoints.addSubgroup (ramKernel K (SeparableClosure K) S)
    (IdeleCoeff (SeparableClosure K) S))]

/-- Extend by one and pull back to the absolute Galois group. -/
def supportedIdeleMap : H2 G Jₛ →+ H2 Γ J :=
  (absoluteIdeleMap K S).comp
    (explicitCoeff2 G Jₛ (extendIdelesS K S) continuous_of_discreteTopology)

/-- The localization of an extended S-idèle class vanishes outside S. -/
theorem ideleBrLocalization_supportedIdeleMap_zero (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ T)
    (x : H2 G Jₛ) : ideleBrLocalization v (supportedIdeleMap K S x) = 0 := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K) := IsSepClosed.lift
  rw [ideleBrLocalization_apply τ, ← map_zero (unitsRepH2Equiv (v.adicCompletion K))]
  apply congrArg
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    simp only [supportedIdeleMap, AddMonoidHom.comp_apply, absoluteIdeleMap,
      explicitCoeff2_eq_explicitMap2]
    refine congrArg _ (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    simp only [cocyclesMap2_apply]
    exact extendIdelesS_supported K S _ v hv τ

private theorem supported_ext (c : ExtComparison G) (x : Ext (trivialZ G) Y 2) :
    extToExplicitTwo B c (x.comp (Ext.mk₀ (supportedLift K S)) (add_zero 2)) =
      explicitCoeff2 G Jₛ (extendIdelesS K S) continuous_of_discreteTopology
        (extToExplicitTwo Jₛ c x) :=
  extToExplicitTwo_coeff Jₛ c (extendIdelesS K S) x

/-- Evaluate on S-idèles via the absolute sum over all places. -/
theorem invTop_ideleClassesSInvariant_supported (c : ExtComparison G)
    (x : Ext (trivialZ G) Y 2) :
    invTop (ideleClassesSInvariant K S)
      (x.comp (Ext.mk₀ (ideleShortComplexS K (SeparableClosure K) S).g) (add_zero 2)) =
      sumLocalInv K (ideleLocalization K (supportedIdeleMap K S (extToExplicitTwo Jₛ c x))) := by
  refine (invTop_lift K S c x).trans ?_
  apply congrArg (sumLocalInv K)
  apply congrArg (ideleLocalization K)
  exact congrArg (absoluteIdeleMap K S) (supported_ext K S c x)

omit [NumberField K] in
private theorem infiniteInvMap_odd_zero (w : InfinitePlace K) (a : Br w.Completion)
    {m : ℕ} (hm : Odd m) (ha : m • a = 0) : infiniteInvMap w a = 0 := by
  rcases w.isReal_or_isComplex with hw | hw
  · have hmem : infiniteInvMap w a ∈ Set.range (infiniteInvMap w) := ⟨_, rfl⟩
    rw [range_infiniteInvMap_of_isReal w hw] at hmem
    have h₂ : (2 : ℕ) • infiniteInvMap w a = 0 := AddSubgroup.torsionBy.nsmul_iff.mp hmem
    have h : m • infiniteInvMap w a = 0 := by rw [← map_nsmul, ha, map_zero]
    obtain ⟨k, rfl⟩ := hm
    rwa [add_smul, one_smul, mul_comm 2 k, mul_smul, h₂, smul_zero, zero_add] at h
  · exact infiniteInvMap_eq_zero_of_isComplex w hw a

private theorem odd_sum (z : H2 Γ J) {m : ℕ} (hm : Odd m) (hz : m • z = 0)
    (F : Finset (HeightOneSpectrum (𝓞 K))) (hF : ∀ v ∉ F, ideleBrLocalization v z = 0) :
    sumLocalInv K (ideleLocalization K z) =
      ∑ v ∈ F, invMap (v.adicCompletion K) (ideleBrLocalization v z) := by
  have hi : ∑ w, infiniteInvMap w ((ideleLocalization K z).2 w) = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    apply infiniteInvMap_odd_zero K w _ hm
    rw [ideleLocalization_snd_apply, ← map_nsmul, hz, map_zero]
  have h : ∀ v ∉ F, (ideleLocalization K z).1 v = 0 := by
    intro v hv
    rw [ideleLocalization_fst_apply]
    exact hF v hv
  rw [sumLocalInv_eq_sum K _ h, hi, add_zero]
  simp only [ideleLocalization_fst_apply]

/-- For classes of odd order only the finite places above S need be summed. -/
theorem invTop_ideleClassesSInvariant_sum (c : ExtComparison G) (x : Ext (trivialZ G) Y 2)
    (hx : ∃ m : ℕ, Odd m ∧ m • x = 0) (F : Finset (HeightOneSpectrum (𝓞 K)))
    (hF : T ⊆ (F : Set (HeightOneSpectrum (𝓞 K)))) :
    invTop (ideleClassesSInvariant K S)
      (x.comp (Ext.mk₀ (ideleShortComplexS K (SeparableClosure K) S).g) (add_zero 2)) =
      ∑ v ∈ F, invMap (v.adicCompletion K)
        (ideleBrLocalization v (supportedIdeleMap K S (extToExplicitTwo Jₛ c x))) := by
  obtain ⟨m, hm, hmx⟩ := hx
  have h₁ : m • extToExplicitTwo Jₛ c x = 0 :=
    (map_nsmul (extToExplicitTwo Jₛ c) m x).symm.trans
      ((congrArg (extToExplicitTwo Jₛ c) hmx).trans (map_zero _))
  have h₂ : m • supportedIdeleMap K S (extToExplicitTwo Jₛ c x) = 0 := by
    rw [← map_nsmul, h₁, map_zero]
  refine (invTop_ideleClassesSInvariant_supported K S c x).trans (odd_sum K _ hm h₂ F ?_)
  exact fun v hv ↦ ideleBrLocalization_supportedIdeleMap_zero K S v (fun h ↦ hv (hF h)) _

end SectionConjecture.Standard
