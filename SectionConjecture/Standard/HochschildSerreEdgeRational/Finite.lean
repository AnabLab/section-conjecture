import SectionConjecture.Standard.HochschildSerreEdgeRational.StableLattice
import SectionConjecture.PartI.LocalPDOpenFinite
import SectionConjecture.Standard.PadicCohomologyFinite

/-!
# Finiteness of rational continuous cohomology via a stable lattice
-/

noncomputable section

open CategoryTheory Topology

namespace SectionConjecture.Standard

variable {p : ℕ} [Fact p.Prime] {N : Type} [Group N] [TopologicalSpace N] [CompactSpace N]

open TauCeti TauCeti.ContCohomology TopRep PartI

attribute [local instance] TopRep.distribMulAction

/-- Finite cohomology for finite discrete `p`-primary modules implies finite-dimensional
cohomology with continuous finite-dimensional `ℚ_p`-coefficients, by passage through
a stable lattice (Tate, *Relations between K₂ and Galois cohomology*, §2). -/
theorem finiteDimensional_continuousCohomology_of_finite_pPrimary
    [IsTopologicalGroup N] [T2Space N]
    (hNfin : ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction N A] [ContinuousSMul N A] [Finite A] (m : ℕ),
      (∀ x : A, p ^ m • x = 0) → ∀ b : ℕ, Finite (continuousCohomology b (ofDiscreteModule ℤ N A)))
    (M : TopRep.{0} ℚ_[p] N) [FiniteDimensional ℚ_[p] M.V] [T2Space M.V]
    (hM : Continuous fun x : N × M.V ↦ M.ρ x.1 x.2) (i : ℕ) :
    FiniteDimensional ℚ_[p] (continuousCohomology i M) := by
  obtain ⟨n, ρ, f, hf, he, hspan, hc⟩ := exists_padic_lattice_rep M hM
  let T := TopRep.of ρ
  have : Module.Finite ℤ_[p] (continuousCohomology i T) := by
    refine PadicCochains.finite_continuousCohomology_of_isPadicTop T
      (PadicCochains.isPadicTop_pi (Fin n)) hc (PadicCochains.finite_quotient_pi (Fin n)) i ?_
    intro A hA hkill
    let : Finite A.V := hA.finite
    let : DiscreteTopology A.V := hA.discrete
    let : ContinuousSMul N A.V := ⟨hA.continuous_action⟩
    have := hNfin A.V 1 (by simpa only [pow_one] using hkill) i
    exact Finite.of_surjective _ (ofDiscreteModuleRestrictScalarsIntEquiv A i).surjective
  have hp : IsUnit (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) := by
    rw [map_natCast]
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit
  have hs := span_range_cohomologySpecialization_eq_top (X := T) (Y := M)
    f hf he (p : ℤ_[p]) hp (by simpa only [map_natCast] using hspan) i
  have hg := Submodule.fg_span_range_semilinear
    (cohomologySpecialization (X := T) (Y := M) f hf i)
  rw [hs] at hg
  exact Module.finite_def.mpr hg

end SectionConjecture.Standard
