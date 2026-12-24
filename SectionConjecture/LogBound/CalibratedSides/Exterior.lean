import SectionConjecture.LogBound.CalibratedSides.Application
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Balance

/-!
# The external comparison including the cost of the digit partition

Section 21, Appendix A, [M, K.3]. Estimate the displacement
from the paired recentered state in the synchronized realization.
-/

namespace SectionConjecture.LogBound.CalibratedSides

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation CAT HodgeBounds HodgeBounds.DiagramBounds
open Filter MeasureTheory
open scoped Alphabet Topology

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} {s : Study r}
    {b : Study.Cast r} {θ : Torus} {A η δ : ℝ}

open HodgeBounds.ShearCalibration AnnularComparison

open Arena
variable [Arena.Facts] [AddCommGroup s.X] {T : Therm} {ε e : ℝ}

variable [AddCommGroup s.L] [AddCommGroup s.H]
  [PeriodBounds.Alphabet s.L] [PeriodBounds.Alphabet s.H]

/-- The charge for the external operand includes the cost of
the digit partition. There is no additivity assumption on it. -/
theorem external (hl : 0 ≤ s.J) (hh : s.J' = s.J + T.width)
    {z : F.A s.X} (hz : Caps T.l T.u z) :
    dist (debut r.G T s.J z) (r.G.bilevel s.partition s.J s.J') ≤
      dist z (run s.partition.symm (F.A.anchor s.L T.l ⊠ F.A.anchor s.H T.u)) +
        carryCost s.partition s.J' := by
  have h : -(s.J - T.l) ≤ T.l := by linarith
  have a := r.G.dist_record_shift_bilevel s.partition (hz.mono h le_rfl)
    h T.le (h.trans T.le) le_rfl
  rw [show T.l + (s.J - T.l) = s.J by ring,
    show T.u + (s.J - T.l) = s.J' by rw [hh, Therm.width]; ring] at a
  exact a

omit [AddCommGroup s.L] [AddCommGroup s.H] in
/-- Move the main permutation into the first tensor factor
and cancel it exactly in the distance. -/
theorem combined {σ : Equiv.Perm s.X} {x z : F.A s.X}
    (hl : 0 ≤ s.J) (hx : Caps T.l T.u x) (hz : Caps T.l T.u z)
    (hs : s.seed θ = run σ.symm (debut r.G T s.J x)) :
    dist (run (lead σ) (debut r.G T s.J (x ⊠ z)))
      (s.seed θ ⊠ r.G.bilevel s.partition s.J s.J') =
      dist (debut r.G T s.J z) (r.G.bilevel s.partition s.J s.J') := by
  rw [hs, debut_pack r.G hl hx hz]
  have e : lead (Y := s.X) σ = ((σ.symm : s.X ⇝ s.X) ⨷ (idG : s.X ⇝ s.X)) := rfl
  rw [e, run_par, run_id, dist_pack_left]

end
end SectionConjecture.LogBound.CalibratedSides
