import SectionConjecture.LogBound.TorusSelection.ScalarSupport
import SectionConjecture.LogBound.SeedEstimates.ShiftedTraversal
import SectionConjecture.LogBound.SeedEstimates.ChartStart

/-!
# The two readings on the scalar program of an issued packet

Trcal 194–216, 236–258. Use the chart and names fixed at the booking.
The family for the simultaneous grid comparison is indexed separately.
The selected smooth grade gives both the change of labels and the pairing
and flag at the visited point.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.TorusSelection.Coverage.ScheduleTemplates

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open SeedEstimates
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation CAT Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Matrix Seating SeedCompilation
open ArchSlice ArchSlice.Wire ArchSlice.Wire.Letters MovingGates.Vertical
open LimitStates Schanuel.MovingFlags
open BoundaryCosts.Physical ShearCalibration CuspRoute HodgeState
open scoped Grid Alphabet UpperHalfPlane

/-- The reference half of calibrated_stops once the whole schedule
has already supplied clearance. No new threshold is required. -/
theorem rim_at_reference {b : TensorBand} {w : CuspRoute Unit}
    {σ : qbar →+* ℂ} {Q : Pool} {S : Bool → ℝ} {k D : ℝ}
    {r : Rows b w} {d : ℕ}
    {wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f)}
    (st : w.Stops) (order : Q.e = w.M.e) (cl : Cleared wet k D)
    (t : Reference r wet d) : Nonempty (w.Rim Q S σ r.ρ r.shear d) := by
  exact w.rim_of_stops wet (fun θ j => ⟨cl.first θ j, cl.fixed θ j⟩)
    (fun θ => w.first_radius st.start st.arc Q order S σ θ (wet θ))
    st.mid st.loop cl.small cl.clear cl.apart r.main r.row r.ρ r.pages
    t.A t.τ t.det t.size t.rows t.m (t.base.trans cl.base.symm) t.y r.pos st.long
    t.back (by rw [cl.base]; exact t.start) t.short
    (by rw [cl.base]; exact t.coords) r.first r.last r.inside r.skip t.read

/-- Compare in the enumerations of the band used by the route. -/
abbrev ScalarChart.AtGrade {b : TensorBand} {M : ℝ} {n : ℕ} (c : ScalarChart b M n)
    {t : c.T} (s : HyperbolicMarking c.P t) (y : Smooth b.n) : Prop :=
  y.B = c.chart.B s.atMark ∧ y.F = c.chart.F s.atMark

namespace Sources

variable {S : ScheduleTemplates} {k η J ε : ℝ} {x : SeedEstimates.Program k η J ε}
    (r : S.Sources x)

/-- The convergence clause supplied by install_cusps, retained for
the very paths that supply the recorded mesh. -/
def Installed (C : ℝ) : Prop :=
  (∀ z, x.P.e = (r.source z).route.M.e) ∧ x.ℓ.S false = C * k ∧
    ∀ σ scale, x.P.Aired σ scale →
      ∀ z, MarkedPath.Converges (CuspPath.paths (r.paths z)) σ scale

variable (a : r.Support) (σ : qbar →+* ℂ)
    [∀ b, DecidableEq (x.ι b)] [∀ b, Fintype (x.ι b)]
    (marks : HodgeState.Marks x.ι x.R) (C : ℝ) (d : ℕ)
    {Tag : x.B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)}
    {β : ∀ j, MarkedBlock (P j) (x.ι j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j))

/-- Read the stationary wire at the measured embedding. The two angles
of the scalar program enter differently. Select the grade at the full
angle and evaluate the restricted marking at its cusp component. -/
structure Measured : Prop where
  installed : r.Installed C
  air : x.P.Aired σ x.ℓ.S
  reference : ∀ z, Nonempty (Reference (r.source z).rows
    ((r.source z).route.wet_of_labels (r.labels z) (installed.2.2 σ _ air z)) d)
  visit : ∀ z ψ,
    let b := band x.ι x.p z
    let m := selected x.p marks z ψ
    let y := inBand b m
    let c := a z
    let τ := (HodgeState.labels m (x.p.bin z).r).toEquiv
    let wet := (r.source z).route.wet_of_labels (r.labels z) (installed.2.2 σ _ air z)
    ∃ (t : c.T) (s : HyperbolicMarking c.P t)
      (v : Visit (r.source z).rows wet c.chart s τ (ψ false)),
      v.name = c.name ∧ t ∈ c.fibres ∧
      c.AtGrade s y ∧
      ChartStart E V z.1 m (c.P.U t) (c.P.z s.atMark)

variable {r a σ marks C d E V}

/-- Reuse a single installed path at every spin. -/
theorem Measured.conv (h : r.Measured a σ marks C d E V) (z) :
    MarkedPath.Converges (CuspPath.paths (r.paths z)) σ x.ℓ.S :=
  h.installed.2.2 σ _ h.air z

/-- The restriction uses the original rows, at phase one in the other slot. -/
abbrev Measured.wet (h : r.Measured a σ marks C d E V) (z) :=
  (r.source z).route.wet_of_labels (r.labels z) (h.conv z)

/-- The complete spin evaluates the same restricted sheet. -/
theorem Measured.wet_spin (h : r.Measured a σ marks C d E V) (z) (ψ : Spin) :
    ∀ j f, Absolute σ (x.P.tint x.ℓ.S ψ ∘ cuspSlot) ((r.source z).route.fibre j f) :=
  h.wet z (ψ false)

theorem Measured.eval_spin (h : r.Measured a σ marks C d E V) (z) (ψ : Spin) :
    evalMarkings σ _ (h.wet_spin z ψ) = markedAt (h.wet z) (ψ false) := rfl

/-- The annular reading on exactly the same measured arithmetic pages. -/
theorem Measured.rim (h : r.Measured a σ marks C d E V) (z : x.B × Fin x.N)
    {D : ℝ} (cl : Cleared (h.wet z) k D) :
    Nonempty ((r.source z).route.Rim x.P x.ℓ.S σ
      (r.source z).rows.ρ (r.source z).rows.shear d) := by
  obtain ⟨t⟩ := h.reference z
  have st := (S.scalar (r.source z).booked).stops
  rw [(r.source z).used.1] at st
  exact rim_at_reference st (h.installed.1 z) cl t

/-- The first edge supplies the ball at the actual starting point
of a member of the fixed family used before taking the grid event. -/
theorem Measured.located (h : r.Measured a σ marks C d E V)
    (z : x.B × Fin x.N) (ψ : Spin) {D H : ℝ}
    (hk : 0 ≤ k) (large : D ≤ H)
    (clear : Cleared (h.wet z) k D) :
    Located E V H k z.1 (selected x.p marks z ψ) := by
  obtain ⟨t, s, v, _, _, _, start⟩ := h.visit z ψ
  have base : v.m.base = (r.source z).route.centre (h.wet z) := by
    rw [← v.m.fixed s.start, v.initial]
    exact clear.first (ψ false) 0
  have holes : ∀ x₀ : ℂ, x₀ ∈ (a z).P.U t ↔
      ∀ i ∈ (r.source z).route.S.C.holes, x₀ ≠ (r.source z).route.centre (h.wet z) i := by
    rw [← base]
    exact v.m.holes
  have long := (S.scalar (r.source z).booked).stops.long
  rw [(r.source z).used.1] at long
  let j : Fin (r.source z).route.r.n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) long⟩
  have edge := clear.edges _ holes (ψ false) j
  rw [show j.castSucc = 0 from rfl, ← v.initial, v.m.coord,
    ← s.loft.coord] at edge
  exact start.located edge hk large

end Sources
end SectionConjecture.LogBound.TorusSelection.Coverage.ScheduleTemplates
end
