import SectionConjecture.LogBound.SignedSamples.TraceLoss
import SectionConjecture.LogBound.TraceRows.Uniform

/-!
# Registering the trace cost and its readings

Lemma 22.4 and (23.3). The trace is entered on the entire H list. Its
common negative vector is the one used by the matched comparison, at
the original scale and on every successful draw.
-/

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

/-- The actual radius and both lists of the negative row evaluations. -/
def Loss.OnRows (T : Loss w P v R n) : Prop :=
  T.radius = (units (P.two w) n j).R ∧ T.len = h ∧
    HEq T.readings (traceReadings w P v lead internal)

namespace TraceSlices

variable [NeZero h] {lead internal} {slots : Slots v f.π.a}
  {region : Region f.π.a} {K L M Z : ℝ}

theorem onRows (g : TraceSlices w P v R lead internal slots region K L M)
    (hM : 0 ≤ M) (hZ : 0 ≤ Z) :
    (g.loss hM hZ).OnRows lead internal :=
  ⟨rfl, rfl, HEq.rfl⟩

/-- The uniform estimate applies at the current order of the marked point.
Its start does not involve the number of windows or the sheet indices. -/
theorem fits {env : Envelope} {a σ C c₀ A : ℝ}
    (g : TraceSlices w P v R lead internal slots region
      (C * (r.round.k i)) (c₀ * (r.round.k i : ℝ) ^ σ) M)
    (hM : 0 < M) (hZ : 0 ≤ Z)
    (hu : region.Uniform r.window.toBand (r.round.k i) C c₀ A)
    (had : r.window.admits a σ) (hA : 0 ≤ A) (hc : 0 < c₀) (hC : 0 ≤ C)
    (hw : Z ≤ env.F * ((r.round.k i : ℝ) / (r.round.k i : ℝ) ^ σ) ^ 2)
    (he : Module.finrank ℚ f.π.F * (M * (A / c₀ * (1 + C))) ≤ env.C ^ 2) :
    (g.loss hM.le hZ).Fits env σ :=
  ⟨c₀, C, A, hu a σ had _ P.point.T.long M hM, hA, hc, hC, le_rfl, le_rfl, hw, he⟩

end TraceSlices

private theorem both_lists {Ω : Type} {m : ℕ}
    (x : ScoredTrace.Readings Ω h) (y : ScoredTrace.Readings Ω m)
    (he : m = h) (hy : HEq y x) {z : Ω} (hz : z ∈ x.active) (R : ℝ) :
    z ∈ y.active ∧ Same R R (x.arc z) (y.arc z) ∧ Same R R (x.common z) (y.common z) := by
  subst m
  rw [eq_of_heq hy]
  exact ⟨hz, Same.refl _ _, Same.refl _ _⟩

variable {lead internal}

omit [NumberField f.π.F] in
/-- The actual negative volumes give the two vectors of the loss on every
valid draw. No almost-everywhere replacement is made after selection. -/
theorem Loss.OnRows.reads {T : Loss w P v R n} (ht : T.OnRows lead internal)
    {z : v.Point p P.Label (Request (2 * f.π.a) d) n} (hz : P.Valid w d z.1.1.2) :
    T.Reads d z (units (P.two w) n j).R
      (((lead z.1.1.2.1).source v false).values (P.atArch w d v z))
      (((internal z.1.1.2.1).source v false).values (P.atArch w d v z)) := by
  unfold Loss.Reads
  rw [ht.1]
  exact both_lists _ _ ht.2.1 ht.2.2 (traceReadings_valid w P d v lead internal hz) _

end SignedSamples

namespace MarkedCatalogue

open RowAssembly SignedSamples PadicSchanuel.LocalWeights VolumeComparison.PriceSelection RowExtension

variable {w P d v R} [HasFullValueGroup] (pool : Fountain p) {D₀ N : ℕ}

/-- The trace identifications needed to register the whole prescribed
table follow at once from the raw readings in every H entry. -/
theorem Prescribed.lossReads_of_rows (ρ : Prescribed w P d v R D₀) (a : Cloud w P d v R N)
    (hr : ∀ n j hn e he, let x := ρ.five n j hn e he
      x.loss.OnRows x.lead x.internal) : ρ.LossReads pool a := by
  intro n j hn e he z hz
  have h := (hr n j hn e he).reads d (z := z) hz.1.1
  exact ⟨h.1, h.2.2⟩

end MarkedCatalogue
end
end SectionConjecture.LogBound
