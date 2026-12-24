import SectionConjecture.Ported.TauCeti.LocalCohomology.Transport
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90

/-!
# Units cohomology on a geometric Galois group

The two connecting maps in the unramified Kummer calculation of draft §5
(`splitglobal.tex`, equation `eq:metrogeo`) use Hilbert 90 and degree-two
vanishing for the units of the geometric tower.
-/

namespace SectionConjecture.Standard

open TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  [TopologicalSpace (Additive Lˣ)] [DiscreteTopology (Additive Lˣ)]

private theorem continuousSMul_galois_units : ContinuousSMul Gal(L/E) (Additive Lˣ) :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun u => stabilizer_isOpen_units (K := E) u.toMul

section Transfer
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [DistribMulAction D (Additive Lˣ)]

omit [IsGalois E L] in
/-- A topological realization of a Galois group carries the cohomology of units
along its action on the underlying field. -/
theorem subsingleton_units_cohomology_of_galoisEquiv
    (i : D ≃ₜ* Gal(L/E))
    (hi : ∀ (g : D) (u : Additive Lˣ), ((g • u).toMul : L) = i g (u.toMul : L))
    (n : ℕ) (h : Subsingleton (continuousCohomology n (ofDiscreteModule ℤ Gal(L/E) (Additive Lˣ)))) :
    Subsingleton (continuousCohomology n (ofDiscreteModule ℤ D (Additive Lˣ))) := by
  let := h
  refine subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv i
    (LinearEquiv.refl ℤ (Additive Lˣ)) (fun g u => ?_) n
  apply Additive.toMul.injective
  apply Units.ext
  change (((i g • u).toMul : L)) = ((g • u).toMul : L)
  rw [Additive.toMul_smul, AlgEquiv.smul_units_def, Units.coe_map, hi]
  rfl

/-- Hilbert 90 for a topological realization of the Galois group of a field extension. -/
theorem subsingleton_units_cohomology_one_of_galoisEquiv
    (i : D ≃ₜ* Gal(L/E))
    (hi : ∀ (g : D) (u : Additive Lˣ), ((g • u).toMul : L) = i g (u.toMul : L)) :
    Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ D (Additive Lˣ))) := by
  let : ContinuousSMul Gal(L/E) (Additive Lˣ) := continuousSMul_galois_units (E := E)
  let := subsingleton_H1_additive_units (K := E) (L := L)
  exact subsingleton_units_cohomology_of_galoisEquiv i hi 1
    (explicitH1AddEquivContinuousCohomology Gal(L/E) (Additive Lˣ)).symm.injective.subsingleton

end Transfer

end SectionConjecture.Standard
