import SectionConjecture.LogBound.MarkedDraws.Tests
import SectionConjecture.LogBound.TraceRows.Charts
import SectionConjecture.LogBound.RowTests.Trace

/-!
# Trace price at the actual complex point

Lemma 22.4 and §23.8. Only the fixed complex ground law and
the working condition affect the trace estimate.
-/

namespace SectionConjecture.LogBound.MarkedDraws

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
open RowLaws

open PriceRows TraceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n : ℕ} (φ : Arch v n P.Label → ℝ)
  (hi : Integrable φ (JointPlan.average (archLaw v R n)))
  (hp : ∀ᵐ x ∂JointPlan.average (archLaw v R n), 0 ≤ φ x)
  {Z : ℝ} (hZ : 0 ≤ Z)

/-- The entry for the internal loss at infinity. Its error
function is integrated directly on the full distribution. -/
def Packet.traceRow : Entry (P.draw w d v R n) where
  c := P.complex w d v R (fun _ _ => ∅) (fun _ _ => MeasurableSet.empty) n
  f := φ
  integrable := hi
  positive := hp
  factor := Z
  scale := hZ

/-- The error at a retained point reads the same marked label,
angles, embedding and price as the other complex observations. -/
theorem Packet.trace_cost (z : v.Point p P.Label (Request (2 * f.π.a) d) n) :
    (P.traceRow w d v R φ hi hp hZ).cost z =
      Z * φ (((z.1.1.2.1, z.1.1.2.2.1), z.1.1.1, z.1.2.1), z.2) := rfl

variable (slots : Slots v f.π.a) (region : Region f.π.a) {K L M A : ℝ}

/-- Sufficient chart information on each fixed slice. An
unrelated ground embedding may carry the zero function. At
a contributing embedding the points are exactly the images of
the shifted list used for all the receiver requests. -/
def Packet.Charted (K L M : ℝ) : Prop :=
  ∀ᵐ x ∂slots.outerLaw R n,
    let f₀ := fun y : P.Label × UnitAddTorus (Fin f.π.a) => φ (slots.recover n (x, y))
    (∀ᵐ y ∂(tags P.Label).prod (Flags.PhaseTests.law f.π.a), f₀ y = 0) ∨
    ∃ a : P.point.C.sample.s.L →ₐ[f.π.F] ℂ,
      a.toRingHom = x.1.1.comp (subq P.point.C.sample.s.L) ∧
      Nonempty (TraceRows.Charts region K L M
        (w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift a) f₀)

omit [NumberField f.π.F] in
include hi hp in
/-- Integrate over all alternatives before the working event.
Here the order in the trace gain is the actual reduced order. -/
theorem Packet.trace_mean (hc : P.Charted w v R φ slots region K L M)
    (ht : region.Controls P.point.T.D K L M A)
    (hn : 0 ≤ fee P.point.T.D K L M A) :
    Fund (JointPlan.average (archLaw v R n)) φ (fee P.point.T.D K L M A) := by
  apply slots.integrate R n hp hi ht P.point.T.long hn
  filter_upwards [hc] with x hx
  rcases hx with h | ⟨a, -, ⟨c₀⟩⟩
  · exact Or.inl h
  · exact c₀.slice P.point.T.long (w.c.grid P.point.Z.points P.point.C.sample.s
      P.readings.shift a f.π.dim rfl)

/-- Charge the internal trace, with the positive part already
taken on the mean over the whole atlas. No receiver density is
paid for this row. -/
theorem Packet.trace_rate {δ α σ H C c₀ : ℝ}
    (h : Adequate r E t i δ) (ha : r.window.admits α σ)
    (hc : P.Charted w v R φ slots region K L M)
    (ht : region.Controls P.point.T.D K L M A)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hc₀ : 0 < c₀) (hH : 0 ≤ H)
    (hK : K ≤ H * (r.round.k i)) (hL : c₀ * (r.round.k i : ℝ) ^ σ ≤ L)
    (hG : Module.finrank ℚ f.π.F * Z * (M * (A / c₀ * (1 + H))) ≤
      RowTests.factor r.window.toBand (r.round.k i) δ C) :
    (P.traceRow w d v R φ hi hp hZ).Rate r.window.toBand (r.round.k i) δ C := by
  have hL' : 0 < L := lt_of_lt_of_le (by
    have : 0 < (r.round.k i : ℝ) := zero_lt_one.trans P.size
    positivity) hL
  have hn : 0 ≤ fee P.point.T.D K L M A := by
    unfold fee
    have : 0 ≤ max (K - Real.log P.point.T.D) 0 := le_max_right _ _
    positivity
  exact ⟨P.input h ha, fee P.point.T.D K L M A, P.trace_mean w v R φ hi hp slots region hc ht hn,
    RowTests.Estimate.trace P.size.le hM hA hc₀ hH P.point.T.long hK hL hZ
      (Nat.cast_nonneg _) le_rfl hG⟩

end
end SectionConjecture.LogBound.MarkedDraws
