import SectionConjecture.LogBound.AffinePackets.Lifting
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericDegree

/-!
# One open in the parameter space for (12.3)

A principal open in the unmarked graph contains the full preimage of
a principal open on the base. Avoiding one polynomial on the sample
therefore suffices for *every* representative, including branches
different from the original embedding.
-/

open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.AffinePackets

noncomputable section

variable {E K ι : Type} [Field E] [Field K] [Algebra E K]

/-- A polynomial condition on the parameters suffices to exclude
any given proper closed set in an affine model. -/
theorem polynomial_open {T : Type} [CommRing T] [IsDomain T] [Algebra E T]
    (x : ι → T) (hd : 0 < sheetDegree E x) {a : T} (ha : a ≠ 0) :
    ∃ P : MvPolynomial ι E, P ≠ 0 ∧ a ∣ MvPolynomial.aeval x P := by
  let : Algebra (MvPolynomial ι E) T := (MvPolynomial.aeval (R := E) x).toRingHom.toAlgebra
  have h : Algebra.IsAlgebraic (MvPolynomial ι E) T := algebraic_finrank_pos hd
  exact (h.1 a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha)

/-- The exceptional polynomial is chosen before specializing and
before choosing an extension to the marked coordinates. -/
theorem extension_open {U V : Subalgebra E K} [Algebra.FiniteType E U]
    [Algebra.FiniteType E V] (h : U ≤ V) (x : ι → U) (hd : 0 < sheetDegree E x) :
    ∃ P : MvPolynomial ι E, P ≠ 0 ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F] (t : U →+* F),
        t (MvPolynomial.aeval x P) ≠ 0 →
          ∃ g : V →+* F, ∀ y : U, g (Subalgebra.inclusion h y) = t y := by
  let : Algebra U V := (Subalgebra.inclusion h).toAlgebra
  have : IsScalarTower E U V := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType U V := .of_restrictScalars_finiteType E U V
  have : IsNoetherianRing U := Algebra.FiniteType.isNoetherianRing E _
  obtain ⟨a, ha, hs⟩ := extend_open (R := U) (S := V) (Subalgebra.inclusion_injective h)
  obtain ⟨P, hp, hpa⟩ := polynomial_open x hd ha
  refine ⟨P, hp, fun F _ _ t ht => ?_⟩
  obtain ⟨g, hg⟩ := hs F t (fun he => ht (zero_dvd_iff.mp (he ▸ map_dvd t hpa)))
  exact ⟨g, fun y => DFunLike.congr_fun hg y⟩

end
end SectionConjecture.LogBound.AffinePackets
