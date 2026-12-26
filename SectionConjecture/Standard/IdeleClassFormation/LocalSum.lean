import SectionConjecture.Standard.IdeleClassFormation.PlaceTransport

/-!
# The sum formula in the given local coordinates

At each prime, match the supplied field factors with places and transport the
Brauer invariant. The class formation over the separable closure then has the
sum formula for the prescribed embeddings and any Ext comparison.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory Abelian Limits NumberField IsDedekindDomain PartI DiscreteMod TauCeti
  TauCeti.ContCohomology TauCeti.ClassFieldTheory

attribute [local instance] fact_prime_of_mem_filter_prime

variable (K : Type) [Field K] [NumberField K] (S : Finset ℕ)

local notation "G" => GalS K (SeparableClosure K) S
local notation "Nₛ" => ramKernel K (SeparableClosure K) S
local notation "Jₛ" => FixedPoints.addSubgroup Nₛ (IdeleCoeff (SeparableClosure K) S)
local notation "J" => idelesS K (SeparableClosure K) S

variable [ContinuousSMul (GalS K (SeparableClosure K) S)
  (FixedPoints.addSubgroup (ramKernel K (SeparableClosure K) S)
    (IdeleCoeff (SeparableClosure K) S))]

private theorem invTop_sum_factors (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)]
    (σ : ∀ p : S.filter Nat.Prime, I p ≃ placesOverPrime K p)
    (c : ExtComparison G) (t : Ext (trivialZ G) J 2) (ht : ∃ m : ℕ, Odd m ∧ m • t = 0) :
    invTop (ideleClassesSInvariant K S)
      (t.comp (Ext.mk₀ (cokernel.π (unitsToIdelesS K (SeparableClosure K) S))) (add_zero 2)) =
      ∑ p, ∑ i, invMap ((σ p i).val.adicCompletion K)
        (ideleBrLocalization (σ p i).val (supportedIdeleMap K S (extToExplicitTwo Jₛ c t))) := by
  have h : placesAboveS K S ⊆
      (Finset.univ.map (factorPlace K S I σ) : Set (HeightOneSpectrum (𝓞 K))) := by
    rw [← range_factorPlace K S I σ]
    rintro _ ⟨a, rfl⟩
    exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩
  exact (invTop_ideleClassesSInvariant_sum K S c t ht _ h).trans
    (sum_factorPlace K S I σ fun v ↦ invMap (v.adicCompletion K)
      (ideleBrLocalization v (supportedIdeleMap K S (extToExplicitTwo Jₛ c t))))

/-- Over the separable closure the class formation invariant is a sum of
injective local invariants for the specified field models and embeddings. -/
theorem exists_localInvariants_ideleClassesS
    (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
    [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, SeparableClosure K →ₐ[K] AlgebraicClosure (Lw p i)) (c : ExtComparison G) :
    ∃ invL : ∀ p i, Br (Lw p i) →+ AddCircle (1 : ℚ), (∀ p i, Function.Injective (invL p i)) ∧
      ∀ t : Ext (trivialZ G) J 2, (∃ m : ℕ, Odd m ∧ m • t = 0) →
        invTop (ideleClassesSInvariant K S)
          (t.comp (Ext.mk₀ (cokernel.π (unitsToIdelesS K (SeparableClosure K) S))) (add_zero 2)) =
            ∑ p, ∑ i, invL p i
              (resPlace K (SeparableClosure K) S p (Lw p i) (ι p i) (c.iso 2 Jₛ t)) := by
  choose σ hσ using fun p : S.filter Nat.Prime ↦ exists_completion_factors K p
    (I p) (Lw p) (hL p)
  choose e he using hσ
  refine ⟨fun p i ↦ completionInvariant (e p i).toRingEquiv,
    fun p i ↦ completionInvariant_injective _, fun t ht ↦ ?_⟩
  refine (invTop_sum_factors K S I σ c t ht).trans ?_
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have h := completionInvariant_resPlace (ι p i) (σ p i) (e p i) (he p i)
    (extToExplicitTwo Jₛ c t)
  refine h.symm.trans (congrArg (completionInvariant (e p i).toRingEquiv) ?_)
  exact congrArg (resPlace K (SeparableClosure K) S p (Lw p i) (ι p i))
    ((explicitH2AddEquivContinuousCohomology G Jₛ).apply_symm_apply (c.iso 2 Jₛ t))

end SectionConjecture.Standard
