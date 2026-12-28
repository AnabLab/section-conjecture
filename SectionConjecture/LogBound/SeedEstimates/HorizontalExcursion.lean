import SectionConjecture.LogBound.MovingGates.ZeroArc
import SectionConjecture.LogBound.SeedEstimates.ExcursionPath
import SectionConjecture.LogBound.SeedEstimates.OrderedVisits

/-!
# Use the same excursion for the reference crossing and the horizontal trip

Trmark 163–216 and trcal 207–258. The horizontal trip starts at
the actual cusp. At the marked tips the valuation is independent of
the vertical angle. Read the same auxiliary columns and the same
issued arithmetic rows as in the vertical comparison.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates MovingGates.Vertical
open Matrix
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} {u : Letters w} {wet : w.Wet} {x : Circle} {Ddet : ℕ}
    (a : u.Excursion wet x Ddet)

/-- At the tip of each excursion the whole evaluated sheet is
unchanged, and its line coordinate is the auxiliary section. -/
theorem Excursion.tip
    (middle : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0)
    (θ : Circle) (i : b.n) :
    let j := (a.order.pos i).succ
    lift wet x θ j = lift wet x 1 j ∧
    lift wet x θ j (Jet.coord w.S.C w.M.F) = a.P.aux (a.P.base a.y) := by
  intro j
  have ne : j ≠ 0 := Fin.succ_ne_zero _
  have last : j ≠ Fin.last w.r.n := a.order.inside i
  have arc := middle j ne last
  have hv := congrArg (fun r => IsVertex w.M w.U (w.r.centre j) r (w.γ j).1) arc
  have eq := lift_interior wet x θ j (IsVertex.zero_arc_support (hv.mp (w.γ j).2))
  refine ⟨eq, ?_⟩
  obtain ⟨v, _, _, _, coord, _, notes⟩ := a.order.at_mark a.s rfl a.sings
  rw [eq, lift_centre wet x j arc, a.centres j ne last, ← coord]
  have land : a.P.z (a.s.loft.mark (v j)) =
      a.P.aux (a.P.base (a.s.loft.mark (v j))) := (notes i).1
  rwa [a.s.loft.coord, a.s.loft.base] at land

variable {k : ℝ} {seed : ThermalData k} {temp : Therm} {W : GridW seed temp}
    {D err η M : ℝ} {L N h : ℕ}

/-- Given the calibrated chart based at this phase, use the single
comparison of the marked tips for the full horizontal tour. The
vertical argument uses this same comparison in `Excursion.steps`. -/
theorem Excursion.horizontal (θ : Circle) (v : Smooth b.n)
    {E : ArchChart a.B} (punctured : a.P.Punctured) (plays : E.Plays N)
    (hB : v.B = E.B a.s.atMark) (hF : v.F = E.F a.s.atMark)
    (cost : PairingBounds b v.B W D (err*η) h)
    (holes : w.S.C.holes.card ≤ h)
    (count : w.C = a.m.C) (jets : 1 ≤ w.C) (size : (w.C : ℝ) ≤ D)
    (length : 2*w.r.n+1 ≤ L)
    (initial : a.m.β a.s.start = lift wet x θ 0)
    (closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1)
    (middle : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0)
    (edges : StopEdges wet (pair x θ) (a.P.U (a.P.base a.y)) D k)
    (first : u.row 0 = 1)
    (frames : ∀ z ∈ a.P.landing, a.P.base z = a.P.base a.y →
      ∀ i, FrameBound (E.B z) (E.F z) (a.B.gen.note (a.c.name i) z) M)
    (large : radius b.I temp.width M ≤ D) :
    a.P.Admits D k a.s.atMark ∧
      Nonempty (ShiftedBandVisits u wet (pair x θ) a.τ W v D (err*η) L) := by
  refine u.ordered_visits wet (pair x θ) a.τ v a.s a.m punctured plays hB hF cost holes
    a.rep a.action count jets size length initial closed edges a.order a.c.name first a.skip
    (fun i => (a.tip middle θ i).2) ?_ frames large
  intro i z hz
  change Reads a.m u.main a.τ z (lift wet x θ (a.order.pos i).succ) _ _ _
  rw [(a.tip middle θ i).1]
  exact a.samples i z hz

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
