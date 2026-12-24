import SectionConjecture.LogBound.CalibratedSides.Profile
import SectionConjecture.LogBound.CalibratedSides.Exterior

/-!
# Two traversals of a loop and the actual peak

Section 21, [M, K.3]. The charge is uniform in casts,
while the main permutation and the two loops can depend on
the phase.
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

variable {L : ℕ} {D R : ℝ}

/-- Data of one paired loop. The first factor has two endpoint
bounds. The second is charged both for its distance to the
external state and for the defect of additivity of the partition.
Each of the two traversals starts and ends at the same pair. -/
structure Pair (s : Study r) [AddCommGroup s.X] [AddCommGroup s.L] [AddCommGroup s.H]
    [PeriodBounds.Alphabet s.L] [PeriodBounds.Alphabet s.H]
    (θ : Torus) (T : Therm) (L : ℕ) (D ε δ : ℝ)
    {η : ℝ} (g : AverageRule F η s.X s.X) where
  x : F.A s.X
  z : F.A s.X
  σ : Equiv.Perm s.X
  cost : ℝ
  pay : Payout T x (width s.H) cost
  energy : T.width * (2 * s.J + T.width) * cost ≤ (ε/2) ^ 2 * Real.log F.k
  seed : s.seed θ = run σ.symm (debut r.G T s.J x)
  cap : Caps T.l T.u z
  near : dist z (run s.partition.symm (F.A.anchor s.L T.l ⊠ F.A.anchor s.H T.u)) +
      carryCost s.partition s.J' ≤ ε/5 * √(Real.log F.k)
  loops : Bool → LoopOperators F η s.X s.X
  trails : ∀ rev, Trail (Lane F η T D (δ*η)) L (x ⊠ z) (x ⊠ z) (loops rev)
  reading : ∀ n, ∀ᶠ i in F.b.U, g n i = render σ (fun rev => loops rev n i)

/-- Apply balance on the paired loop. No separate assumption
on the radial profile or on the motion of the peak is needed. -/
theorem ring {g : AverageRule F η s.X s.X}
    (hk : 1 < F.k) (he : 0 < ε) (hl : 0 ≤ s.J)
    (hh : s.J' = s.J + T.width) (hr : s.J ≤ R) (hw : width s.X ≤ R * Real.log F.k)
    (hb : Balance F T L D R (ε/5) δ η) (p : Pair s θ T L D ε δ g) :
    CalibrationTest r ε δ g (s.seed θ) (fun n => F.stepRead n s.partition s.J s.J') := by
  have hi := hb hw hw s.J hl hr _ (p.pay.caps.pack p.cap)
    p.loops p.trails p.σ g p.reading r
  have hv := profile hk hl hh he p.seed p.pay p.energy
  refine hi.chime he hk ?_ hv (r.jointEstimate.step s.partition hl
    (by rw [hh]; exact add_nonneg hl T.width_nonneg))
  rw [combined hl p.pay.caps p.cap p.seed]
  exact (external hl hh p.cap).trans p.near

end
end SectionConjecture.LogBound.CalibratedSides
