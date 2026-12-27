import SectionConjecture.LogBound.InternalSheets.ObservationDisk
import SectionConjecture.LogBound.PeriodBoxes.DivisorMetric
import SectionConjecture.LogBound.SignedSamples.CommonLifts

/-!
# The common path for the physical label

Trmean 316–323. The initial lift is common to all angles at an
accepted label. Its path is defined on an open disk and ends at
the displaced value used by the signed sample.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples

open SAV IntermediateField Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision Counterexample.Coordinates.Prepared
open MarkedDraws Vertical AGp.Mark PeriodBoxes Trace TraceRows

attribute [local instance] Counterexample.Coordinates.completedAlgebra
attribute [local instance] Packet.ground Packet.tower Packet.positive

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}
  [Algebra f.π.F ℂ] {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀) (P : Packet r E D B W t i w.q)

open InternalSheets OAI.Analysis.Harmonic PriceRows RowLaws Metric
open scoped OAI.Analysis.Harmonic

variable {ι : Type} [Fintype ι] (q : Origin f.π.A f.π.a) (V : ι → Cut f.π.A) (hg : 0 < f.π.a)
local notation "dataD" => Cut.divisors q V hg

private theorem exp_of_projection {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ}
    (c : PeriodBoxes.Coordinates A (2 * g)) (q : Origin A g) (y : Space g) (x : A.Point ℂ)
    (h : TraceRows.project (c.periods q.lie).choose y = c.loc x) :
    (model A).exp (base F ℂ) (q.lie y) = points A ℂ x := by
  rw [← (c.periods q.lie).choose_spec, h]
  exact congrArg (points A ℂ) (c.loc.symm_apply_apply x)

private theorem division_exp (a : P.point.C.sample.s.L →ₐ[f.π.F] ℂ) (t : P.Label)
    (y : Space f.π.a)
    (h : TraceRows.project ((dataD).sections w.c).region.B y =
      w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift a t) :
    (model f.π.A).exp (base f.π.F ℂ) (q.lie y) =
      points f.π.A ℂ (f.π.A.map a
        (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift t)) :=
  exp_of_projection w.c q y
    (f.π.A.map a (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift t)) h

set_option maxHeartbeats 400000 in
/-- Lift all packet labels once. The accepted ones have a common
path over the specified angular observation, with the actual division
point as its starting value and the exact displaced endpoint.
The depth thresholds depend only on the period region. -/
theorem common_label_paths (hU : U₀ ⊆ TraceRows.good (dataD).M) :
    let region := ((dataD).sections w.c).region
    ∃ L₀ K₀ : ℝ, ∀ a : P.point.C.sample.s.L →ₐ[f.π.F] ℂ, ∃ y : P.Label → Space f.π.a,
      ∀ t : P.Label,
        accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift t a.toRingHom →
        y t ∈ region.D ∧ TraceRows.project region.B (y t) =
          w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift a t ∧
        (model f.π.A).exp (base f.π.F ℂ) (q.lie (y t)) =
          points f.π.A ℂ (f.π.A.map a
            (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift t)) ∧
        ∀ {v : RowLaws.Parameters} {n j h : ℕ} {s K : ℝ}
          {internal : P.Label → MarkedRows (P.two w) n j h s (v.ordinary + v.privateDim)}
          (axes : CommonAxes internal f.π.a K), K₀ ≤ K → ∃ ρ > 1,
          ∀ L ≥ L₀, ∀ outer : axes.slots.Outer n, ∀ inner : UnitAddTorus (Fin f.π.a),
            let path := fun z => y t + q.κ (axes.ray outer inner t z)
            DifferentiableOn ℂ path (ball 0 ρ) ∧ Set.MapsTo path (ball 0 ρ) (region.domain L) ∧
              path 0 = y t ∧ w.c.point (TraceRows.project region.B (path 1)) =
                displaced w P (dataD) a t (axes.vector outer inner t) := by
  intro region
  refine (CommonAxes.observation_disk region q).elim fun L₀ h =>
    h.elim fun K₀ h => ⟨L₀, K₀, ?_⟩
  intro a
  refine (exists_common_lifts w P (dataD) hU a).elim fun y hy => ⟨y, ?_⟩
  intro t ht
  have h₀ := hy t ht
  refine ⟨h₀.1.1, h₀.1.2, division_exp w P q V hg a t (y t) h₀.1.2, ?_⟩
  intro v n j m s K internal axes hK
  refine (h axes hK t).elim fun ρ hs => ⟨ρ, hs.1, ?_⟩
  intro L hL outer inner path
  have hp := hs.2 L hL (y t) h₀.1.1 outer inner
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
  exact (congrArg (fun z => w.c.point (TraceRows.project region.B z)) hp.2.2.2).trans (h₀.2 _)

end SectionConjecture.LogBound.SignedSamples
