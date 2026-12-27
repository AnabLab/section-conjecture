import SectionConjecture.LogBound.MovingGates.Vertical.Uniform
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.LoopProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopAccuracy

/-!
# Exponential accuracy on sampled pages

For the fixed-centre comparison in trcal 289–312 and [M] 8121–8227
only the sampled entries have a path. Apply the two-direction loop
estimate of OAI to each such entry, with a common error constant.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison Rect
open ShearCalibration CompositeHeights
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open Matrix Real
open scoped Alphabet Matrix.Norms.L2Operator Classical
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid

/-- Two trails from the identity to the ideal permutation and its inverse
give a centre estimate uniform in the page lengths, the cloud index,
the number of modes and the ideal action in both sectors. -/
theorem page_accuracy_of_flip (K : ℝ) (hK : 0 ≤ K) (N : ℕ) :
    ∃ H : ℝ, ∀ {L : TensorBand} (ideal : Bool → PeriodCalibration.Token L)
      (_ : ideal true = (ideal false)⁻¹) (l : ℕ → ℕ) (i d : ℕ)
      {p : Equiv.Perm (L.strip l i d)} {f g : Matrix (L.strip l i d) (L.strip l i d) ℂ},
      p = Transit.stamp L l i d (ideal false) →
      Trail (Jet.Click K d) N 1 p f → Trail (Jet.Click K d) N 1 p⁻¹ g →
      ‖(double f g).val - (pm ℂ (pageSector l (Fin d) ideal i)).val‖ ≤
        exp (H - d) := by
  obtain ⟨C, hC, bound⟩ := Jet.loopError K hK N
  refine ⟨log C, ?_⟩
  rintro L ideal flip l i d p f g rfl hf hb
  rw [show pageSector l (Fin d) ideal i =
        Jet.bidir (Transit.stamp L l i d (ideal false))
        from pageSector_eq_bidir (l := l i) flip,
    sub_eq_add_neg (log C), exp_add, exp_log hC]
  exact (bound (Nat.cast_nonneg d) hf hb).1

/-- Two trails from the identity to the ideal permutation and its inverse
give a centre estimate uniform in the page lengths, the cloud index,
the number of modes and the shear matrix. -/
theorem page_accuracy (K : ℝ) (hK : 0 ≤ K) (N : ℕ) :
    ∃ H : ℝ, ∀ {L : TensorBand} (A : Matrix L.n L.n ℤ) (l : ℕ → ℕ) (i d : ℕ)
      {p : Equiv.Perm (L.strip l i d)} {f g : Matrix (L.strip l i d) (L.strip l i d) ℂ},
      p = Transit.stamp L l i d (PeriodCalibration.pocket L A false) →
      Trail (Jet.Click K d) N 1 p f → Trail (Jet.Click K d) N 1 p⁻¹ g →
      ‖(double f g).val - (pm ℂ (pageSector l (Fin d) (PeriodCalibration.pocket L A) i)).val‖ ≤
        exp (H - d) := by
  obtain ⟨H, good⟩ := page_accuracy_of_flip K hK N
  exact ⟨H, fun A => good _ (PeriodCalibration.pocket_flip _ A)⟩

end
end SectionConjecture.LogBound.MovingGates.Vertical
