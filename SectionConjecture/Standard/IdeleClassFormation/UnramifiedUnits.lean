import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.SemilocalUnits
import SectionConjecture.Ported.TauCeti.TateCohomology.Pi

/-!
# Cohomology of local units outside `S` at a finite Galois level

Let `L/K` be a Galois extension of number fields unramified at all finite primes outside
`S`. Group the units `𝒪_wˣ` at these primes by the prime `v` of `K` below `w`. At each `v`,
Shapiro's lemma reduces the computation to the unramified local extension. The cohomology
of the entire product therefore vanishes in positive degrees. This is the finite-level
calculation for Milne, *Arithmetic Duality Theorems*, I.4.4.
-/

namespace SectionConjecture.Standard

open CategoryTheory Limits IsDedekindDomain TauCeti TauCeti.ClassFieldTheory
open scoped NumberField AdicCompletionExtension

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- The product of the local unit groups outside `S` has zero positive cohomology for
any Galois extension of number fields unramified outside `S`. -/
theorem isZero_groupCohomology_unitsOutside {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) ∉ S →
      Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) (n : ℕ) [NeZero n] :
    IsZero (groupCohomology (Rep.Pointwise.pi fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦
      semilocalIntegralUnitsRep L v.1) n) := by
  let M := fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦ semilocalIntegralUnitsRep L v.1
  have (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) :
      Subsingleton (tateCohomology (M v) n) := by
    obtain ⟨v, hv⟩ := v
    obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
    have := hS w hv
    exact ModuleCat.subsingleton_of_isZero
      (isZero_tateCohomology_semilocalIntegralUnitsRep_of_neZero (w.under (𝓞 K)) w n)
  have ht : IsZero (tateCohomology (Rep.Pointwise.pi M) n) :=
    ModuleCat.isZero_iff_subsingleton.2
      (TauCeti.TateCohomology.linearEquivPi M n).toEquiv.subsingleton
  exact ht.of_iso ((_root_.TateCohomology.isoGroupCohomology n).app _).symm

end SectionConjecture.Standard
