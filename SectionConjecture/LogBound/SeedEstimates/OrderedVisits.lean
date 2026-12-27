import SectionConjecture.LogBound.SeedEstimates.ClosedTour
import SectionConjecture.LogBound.SeedEstimates.StopLifts
import SectionConjecture.LogBound.SeedEstimates.VisitOrder
import SectionConjecture.LogBound.SeedEstimates.IssuedVisits

/-!
# Visits on the original horizontal band

Trcal 207–258. The ordered auxiliary insertions use the same
arithmetic row tests as the vertical reference crossing. Use the
actual price tolerance on the grid and keep the initial flag and
the frame of the original disk sample.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Matrix
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} (u : Letters w) (wet : w.Wet) (θ : Spin) (τ : Equiv.Perm b.X)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}
    {B : MarkedBlock P b.n} {E : ArchChart B} {N : ℕ}
    {k : ℝ} {a : ThermalData k} {temp : Therm} {W : GridW a temp}
    {D err η M : ℝ} {L h : ℕ} {d : b.n → ℕ}

local notation "δ" => evalMarkings σ (w.palette θ) (wet θ)

/-- The same grade and phase pass the entrance test and give the
horizontal visit on the chosen band. The reads apply to arbitrary
lifts of the prescribed auxiliary point on this marked plane. -/
theorem ordered_visits (v : Smooth b.n)
    (s : HyperbolicMarking P t) (m : MarkedLine w.M s.p b)
    (punctured : P.Punctured) (plays : E.Plays N)
    (hB : v.B = E.B s.atMark) (hF : v.F = E.F s.atMark)
    (cost : PairingBounds b v.B W D (err*η) h)
    (holes : w.S.C.holes.card ≤ h)
    (rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B))
    (action : ∀ g, u.main g = τ⁻¹ * m.action g * τ)
    (count : w.C = m.C) (jets : 1 ≤ w.C) (size : (w.C : ℝ) ≤ D)
    (length : 2*w.r.n+1 ≤ L) (initial : m.β s.start = δ 0)
    (closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1)
    (edges : StopEdges wet θ (P.U t) D k)
    (o : ExcursionOrder d w.r.n) (name : b.n → B.gen.Name)
    (first : u.row 0 = 1) (skip : ∀ j : Fin w.r.n, j ∉ Set.range o.pos → u.row j.succ = 1)
    (aux : ∀ i, δ (o.pos i).succ (Jet.coord w.S.C w.M.F) = P.aux t)
    (read : ∀ i z, s.loft.mark z ∈ P.landing →
      Reads m u.main τ z (δ (o.pos i).succ) (u.row (o.pos i).succ) i
        (B.gen.note (name i) (s.loft.mark z)))
    (frames : ∀ x ∈ P.landing, P.base x = t →
      ∀ i, FrameBound (E.B x) (E.F x) (B.gen.note (name i) x) M)
    (large : radius b.I temp.width M ≤ D) :
    P.Admits D k s.atMark ∧
      Nonempty (ShiftedBandVisits u wet θ τ W v D (err*η) L) := by
  obtain ⟨admit, y, start, finish, coord, near⟩ :=
    stop_lifts wet θ s m initial closed (Nat.lt_of_lt_of_le (by decide : 0 < 2) o.long) edges
  have lands (i : b.n) : s.loft.mark (y (o.pos i).succ) ∈ P.landing := by
    change P.z _ = P.aux (P.base _)
    rw [s.loft.base, s.loft.coord, ← coord, aux]
  refine ⟨admit, ?_⟩
  unfold ShiftedBandVisits
  rw [hB, hF]
  rw [hB] at cost
  exact u.closed_tour wet θ τ s m punctured plays cost holes rep action count jets size length
    y start finish initial closed coord near o.pos name first skip lands
    (fun i => read i _ (lands i)) frames large

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
