import SectionConjecture.LogBound.SeedEstimates.MatchedShift

/-!
# The finite reset of an issued seed ticket

Trmark 189–220, 298–332 and trwindow 92–116. Read the issued ticket,
the central frame and the nominated home in the same rooted stalk.
Only the last comparison depends on the chart. Left multiplication
for pushes fixes the order of both comparisons.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Matrix HodgeState Schanuel Circuit Letters
open scoped Grid Alphabet

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} {u : w.Letters}

/-- The ticket is the actual zero vertex. The central frame lies over
the same formal point and is fixed before choosing a return. -/
structure Ticket (w : Wire b ℓ σ) where
  central : w.M.MixedMarking w.U
  step : w.M.G
  carries : w.M.F.push step (w.γ 0).1 = central.1

namespace Ticket

/-- Determine the step from the two issued markings, without a chart. -/
def ofCentral (w : Wire b ℓ σ) (centre : w.r.centre 0 = w.S.c)
    (arc : w.r.arc 0 = Polynomial.X) (c : w.M.MixedMarking w.U) : Ticket w :=
  ⟨c, (initial_shift w centre arc c).choose, (initial_shift w centre arc c).choose_spec.1⟩

variable (i : Ticket w) (p : u.Program)

/-- The finite transition used on the feed of this bin. -/
def matrix : GL b.n (Word b.R) := p.down i.step

/-- Freeness fixes the order of multiplication. The two comparisons
are on the actual formal sheets, before evaluating any series. -/
theorem factor {t : w.M.MixedMarking w.U} {shift a : w.M.G}
    (src : w.M.F.push shift (w.γ 0).1 = t.1)
    (endpt : w.M.F.push a i.central.1 = t.1) : shift = a * i.step := by
  have := CompositeHeights.coreDomain w.U.Var qbar
  have := CompositeHeights.countable_cage w.S.C
  have same : (w.γ 0).1.comp (algebraMap w.S.C.B w.M.F.A) =
      t.1.comp (algebraMap w.S.C.B w.M.F.A) := by
    rw [← src]
    exact RingHom.ext fun z => (congrArg (w.γ 0).1 ((w.M.F.act shift⁻¹).commutes z)).symm
  apply (w.M.F.unique_push (w.γ 0).1 t.1 same).unique src
  rw [Torsor.push_mul, i.carries, endpt]

/-- A lift of the change from central to home transports every
diagonal grade. The reset of the transported grades reduces to
the ticket's prescribed matrix regardless of this choice of lift. -/
theorem compare {t : w.M.MixedMarking w.U} {shift : w.M.G}
    (src : w.M.F.push shift (w.γ 0).1 = t.1)
    (D : GL b.n ℤ_[2]) (reduced : reduceP b.R D = p.down shift) :
    ∃ (a : w.M.G) (d₀ d : GL b.n ℤ_[2]),
      w.M.F.push a i.central.1 = t.1 ∧ shift = a * i.step ∧
      reduceP b.R d₀ = p.down a ∧ d₀ * d = D ∧
      reduceP b.R d₀ * i.matrix p = p.down shift ∧
      reduceP b.R d = i.matrix p ∧
      ∀ z : Smooth b.n, placed d (placed d₀ z) = placed D z := by
  obtain ⟨a, ha⟩ := w.M.exists_push_eq w.U i.central t
  obtain ⟨d₀, hd⟩ := lift_level b.R (p.down a)
  have hs := i.factor src ha
  have eq : reduceP b.R d₀ * i.matrix p = p.down shift := by
    rw [hs, map_mul, hd, matrix]
  refine ⟨a, d₀, d₀⁻¹ * D, ha, hs, hd, mul_inv_cancel_left _ _, eq, ?_, placed_undo d₀ D⟩
  apply mul_left_cancel (a := reduceP b.R d₀)
  rw [← map_mul, mul_inv_cancel_left, reduced, eq]

end Ticket
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
