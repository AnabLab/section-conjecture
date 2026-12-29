import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import SectionConjecture.LogBound.AffinePackets.Lifting
import SectionConjecture.LogBound.GeneratingLine.OrderedLine
import SectionConjecture.LogBound.GeneratingLine.LineNormalize

/-! Ordering punctures over a neighbourhood of the reference point. -/

set_option autoImplicit false
noncomputable section
open Polynomial
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {R : Type} [CommRing R]

/-- Normalize and split the punctures while retaining the given complex
point on the base, the constant cusp, and the auxiliary section at one. -/
theorem ordered_at [IsDomain R] (π : R →+* ℂ) (p : R[X])
    (hd : (p.map π).natDegree = p.natDegree) (deg : 2 ≤ p.natDegree)
    (hs : (p.map π).Separable) (ha : (p.map π).eval 1 ≠ 0) (hc : p.eval 0 = 0) :
    ∃ d : R, π d ≠ 0 ∧ ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T)
      (_ : Algebra (Localization.Away d) T) (_ : Module.Finite (Localization.Away d) T)
      (_ : Module.Free (Localization.Away d) T) (_ : Algebra.Etale (Localization.Away d) T)
      (C : PuncturedLineData T), C.cusp ∧ C.aux = 1 ∧ C.large ∧
        ∃ u : Tˣ, C.divisor = p.map ((algebraMap (Localization.Away d) T).comp
          (algebraMap R (Localization.Away d))) * Polynomial.C u.val := by
  obtain ⟨d, hπ, q, u, he, hq, sq, h₁, dq⟩ := normalize_at π p hd hs.ne_zero hs ha
  let _ : IsDomain (Localization.Away d) :=
    Localization.Away.isDomain (show d ≠ 0 from fun h => hπ (h ▸ π.map_zero))
  have h₀ : q.eval 0 = 0 := by
    have h := eval_map_apply (p := p) (f := algebraMap R (Localization.Away d)) 0
    rw [_root_.map_zero, hc, _root_.map_zero] at h
    rw [he, eval_mul, h, zero_mul]
  obtain ⟨T, _, _, _, _, _, _, C, hC, cusp, aux, large⟩ :=
    ordered_line q hq sq (dq.symm ▸ deg) h₀ h₁
  refine ⟨d, hπ, T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, C, cusp, aux, large, Units.map (algebraMap (Localization.Away d) T).toMonoidHom u,
    ?_⟩
  rw [hC, he, Polynomial.map_mul, map_map, map_C]
  rfl

/-- A reference point in the chosen open lifts to the finite free cover.
The ordering algebra may have several connected components. -/
theorem lift_ordered_at (π : R →+* ℂ) {d : R} (hπ : π d ≠ 0)
    (T : Type) [CommRing T] [Nontrivial T] [Algebra (Localization.Away d) T]
    [Module.Finite (Localization.Away d) T] [Module.Free (Localization.Away d) T] :
    ∃ σ : T →+* ℂ, σ.comp ((algebraMap (Localization.Away d) T).comp
      (algebraMap R (Localization.Away d))) = π := by
  let f : Localization.Away d →+* ℂ :=
    IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr hπ)
  obtain ⟨σ, hσ⟩ := AffinePackets.lift_of_image (S := T) f
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat _)
  refine ⟨σ, ?_⟩
  rw [← RingHom.comp_assoc, hσ]
  exact IsLocalization.Away.lift_comp d (isUnit_iff_ne_zero.mpr hπ)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
