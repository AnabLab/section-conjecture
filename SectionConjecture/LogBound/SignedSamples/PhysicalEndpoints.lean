import SectionConjecture.LogBound.InternalSheets.CommonAxes
import SectionConjecture.LogBound.SignedSamples.CommonLifts
import SectionConjecture.LogBound.SignedSamples.GateSlices

/-!
# Physical common points on the marked cover

Lemma 22.4, addendum Proposition 42(d), trperiod 981–998 and trmean 316–323.
The sheet assignment may verify its endpoint on the group. The trace calculation
then uses the same lift at every perturbation of a given label. The actual row
coordinates determine the group argument.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows

open CostedLists Volume

namespace SignedSamples
variable {w P v R} {h : ℕ} {q : ℝ}
  (lead internal : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim))

attribute [local instance] TraceRows.Slots.outer_prob

open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot
open InternalSheets Scored Trace

variable {X : Type} [Fintype X] [DecidableEq X] {bank : Scored.Bank X}
  {I J : Type} {u v₀ : Term (FullRows.Atom I J)}
  {δ : Branch (FullRows.Atom I J)} {Y : Type} [TopologicalSpace Y]
  {K L M : ℝ}

variable {ι : Type} [Fintype ι] (D₀ : Divisors f.π.A f.π.a ι)
    (axes : CommonAxes internal f.π.a K)
    (o₀ : axes.slots.Outer n)
    (F : Cover Y h (D₀.sections w.c).region.B ((D₀.sections w.c).region.domain L)
      bank (units (P.two w) n j).lam (Branch.compile u) δ)

set_option maxHeartbeats 400000 in
omit [NumberField f.π.F] in
/-- Reduce the two endpoint conditions to the arc assignment and a group point
calculation on the actual independent arguments. The lifts are chosen before the
inner sample, and the same winding works at every restricted embedding. -/
theorem physical_endpoints (hU : U₀ ⊆ TraceRows.good D₀.M)
    (a : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
    (hrows : ∀ᵐ z ∂(tags P.Label).prod (Flags.PhaseTests.law f.π.a),
      accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift z.1 a.toRingHom →
      (∃ y ∈ (D₀.sections w.c).region.C,
        F.Assigned (lead z.1) (axes.slots.recover n (o₀, z)) v₀ y) ∧
      ∃ y, F.Assigned (internal z.1) (axes.slots.recover n (o₀, z)) v₀ y ∧
        w.c.point (TraceRows.project (D₀.sections w.c).region.B y) =
          displaced w P D₀ a z.1 (axes.vector o₀ z.2 z.1)) :
    let region := (D₀.sections w.c).region
    ∃ x : P.Label → Space f.π.a,
      ∀ᵐ z ∂(tags P.Label).prod (Flags.PhaseTests.law f.π.a),
        accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift z.1 a.toRingHom →
        (x z.1 ∈ region.D ∧ TraceRows.project region.B (x z.1) =
          w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift a z.1) ∧
        (∃ y ∈ region.C, F.Assigned (lead z.1) (axes.slots.recover n (o₀, z)) v₀ y) ∧
        F.Assigned (internal z.1) (axes.slots.recover n (o₀, z)) v₀
          (x z.1 + region.κ (Trace.angle K (axes.winding.radians z.2))) := by
  obtain ⟨x, hx⟩ := exists_common_lifts w P D₀ hU a
  refine ⟨x, ?_⟩
  filter_upwards [hrows] with z hr ha
  obtain ⟨hxz, hpoint⟩ := hx z.1 ha
  obtain ⟨hl, y, ⟨l, hi, hp, he⟩, hy⟩ := hr ha
  refine ⟨hxz, hl, l, hi, fun i => (hp i).trans ?_, he⟩
  apply w.c.point.injective
  rw [hy, axes.perturbation, hpoint]

end SignedSamples
end
end SectionConjecture.LogBound
