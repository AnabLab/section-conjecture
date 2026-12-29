import SectionConjecture.LogBound.SeedEstimates.TicketSegment
import SectionConjecture.LogBound.SeedEstimates.OpeningRail
import SectionConjecture.LogBound.SeedEstimates.TablePoint
import SectionConjecture.LogBound.SeedEstimates.CuspRail

/-!
# Lift the displacement at a table point on the prescribed closed sheet

Trmark 370–395 and 426–433. Retain the path of the original desk
and use the ticket on that same chart throughout.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open Transport.PeriodCalibration MarkedCharts HallFrames
open ArchSlice DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Specialize
open scoped Grid Alphabet
open Transport.Transit PuiseuxBounds TraceCharts LocalSplitting RoomCap Polynomial Metric

variable {I : Type} [Fintype I] [DecidableEq I] {J : Hall}
    {O : VariationTuple} {A : TensorPresentation O I}
    {C : Cage J} {f : ∀ j, Pass C.W (O.U j)}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    {p : Placement C P (fun t => (π t).toRingHom)}
    {m det bound : ℕ} {G : NamedFrame A f p m det bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : Wire ⟨FI.of I, K⟩ ℓ σ}
    {a : TablePoint G w} {R : Type} [CommRing R] [Algebra R[X] J.A]
    {ev : J.A →+* R} {χ : R →+* ℂ} (μ : a.Motion ev χ)

open Tangent CuspLine
local notation "edge₀" => rooted C G.cusp ℓ.d

/-- A fixed motion supplies the entire lift on the face, including
the estimate on the raw ticket used at the stationary return. -/
theorem TablePoint.Motion.room_path (room : w.Room)
    (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    (θ : Path ((μ.q μ.z₀).comp ev) (χ.comp ev))
    (leg : ∀ t, θ t = (μ.q ((1 - (t : ℝ)) • μ.z₀ + (t : ℝ) • μ.z₁)).comp ev)
    (r : Room w.S.c w.M.F w.M.e) (all : FullRoom r) (reads : Reads r)
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ) (raw : Wire.Ticket w)
    (written : raw.central.1 = (RoomEndpoint.liftThrough w.M w.U r δ hδ).marking)
    (j : r.D →+* (edge₀).A)
    (hj : j.comp (algebraMap (Polynomial w.S.A) r.D) =
      rail C G.cusp ℓ.d a.table.base.toRingHom) :
    w.M.q (w.U.u 0) = 0 ∧
    ∃ l : Path ((σ.comp δ).comp (algebraMap r.D r.E)) (((χ.comp ev).comp (edge₀).base).comp j),
      (∀ t, (l t).comp (algebraMap (Polynomial w.S.A) r.D) =
        eval₂RingHom ((θ t).comp a.table.base.toRingHom) 0) ∧
      ∀ t, Inside (w := w) (RoomEndpoint.liftThrough w.M w.U r δ hδ)
        (displacement w ((l t).comp (algebraMap (Polynomial w.S.A) r.D))) := by
  have finish := along_face (E := edge₀) a.table r _ (rail_X ..) j hj
    ((μ.q μ.z₁).comp ev) (rail_face ..)
  have last := congrArg (fun u : R →+* ℂ => u.comp ev) μ.end_eq
  obtain ⟨origin, l, above, inside⟩ := ticket_segment w room μ.u a.table.base.toRingHom
    hev μ.axis μ.h μ.pass μ.q μ.b₀ μ.cont μ.coords μ.zero μ.one μ.start μ.move
    (θ.cast rfl last) leg r a.hole δ hδ j _ finish
  exact ⟨origin, l.cast rfl (congrArg (fun u => (u.comp (edge₀).base).comp j) last.symm),
    above, inside _ all reads raw.step (raw.carries.trans written)⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
