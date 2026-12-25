import SectionConjecture.LogBound.SignedSamples.Five
import SectionConjecture.LogBound.SignedSamples.Four
/-!
# The blocks read off the programs at a sample

Section 23.8 and Lemma 22.4; blueprint `Proof-PrescribedRows.md` §7. The table of
`MarkedCatalogue` records, at every successful sample, a signed block together with the proof that
the programs of the series read it (`MarkedCatalogue.Reading.checked`). Here the block is read off
the programs themselves: each list is the list of values of the test at the sample, renumbered and
put in the scale of the reading (`Same.rescale`), so `Match.Reads`, `Four.Reads` and `Five.Reads`
hold by construction. For the five comparisons of `H` two conditions remain: the sample is active
for the trace loss, and the common readings of the loss are the complex list of the internal test.
-/

namespace SectionConjecture.LogBound.SignedSamples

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
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags
variable {N h : ℕ} (rows : Fin N → Entry (P.draw w d v R n))
  (z : v.Point p P.Label (Request (2 * f.π.a) d) n) {W₀ A : ℝ}

variable [HasFullValueGroup] (pool : Fountain p)


omit [HasFullValueGroup] in
/-- Rescale and renumber a list: the two lists are the same by construction. -/
theorem Same.rescale {q : ℕ} {R S : ℝ} (hR : R ≠ 0) (e : Fin h ≃ Fin q) (y : Fin q → ℝ) :
    Same R S (fun i => R * (y (e i) / S)) y :=
  ⟨e, fun _ => mul_div_cancel_left₀ _ hR⟩

namespace Match

variable {w P d v pool} (T : Match w P d v pool n j)

/-- The receiver list of a matched test at the sample, renumbered and in the scale `Rp`. -/
def seeReceiver (hn : ∀ a, (T.forms a).n = h) (Rp : ℝ) : Fin h → ℝ :=
  fun i => Rp * ((T.receiver z.1.1.2.1).values (P.atReceiver w d v z T.ν)
    (finCongr (hn z.1.1.2.1).symm i) / (units (P.two w) n j).R)

/-- The complex list of a matched test at the sample, renumbered and in the scale `Rc`. -/
def seeSource (hn : ∀ a, (T.forms a).n = h) (Rc : ℝ) : Fin h → ℝ :=
  fun i => Rc * ((T.source z.1.1.2.1).values (P.atArch w d v z)
    (finCongr (hn z.1.1.2.1).symm i) / (units (P.two w) n j).R)

omit [NumberField f.π.F] in
/-- The lists read off a matched test are its readings. -/
theorem reads_see (hn : ∀ a, (T.forms a).n = h) {Rp Rc : ℝ} (hp : Rp ≠ 0) (hc : Rc ≠ 0) :
    T.Reads R z Rp Rc (T.seeReceiver z hn Rp) (T.seeSource z hn Rc)
      ((T.forms z.1.1.2.1).target R) :=
  ⟨rfl, Same.rescale hp _ _, Same.rescale hc _ _⟩

end Match

namespace Four

variable {w P d v pool} (T : Four w P d v pool n j)

/-- The block read off the four comparisons at the sample. -/
def see (hp : ∀ a, (T.plus.forms a).n = h) (hm : ∀ a, (T.minus.forms a).n = h)
    (Rp Rc : ℝ) : Signed.Block h where
  receiver := ⟨T.plus.seeReceiver z hp Rp, T.minus.seeReceiver z hm Rp⟩
  source := ⟨T.plus.seeSource z hp Rc, T.minus.seeSource z hm Rc⟩
  internal := 0
  E := (T.plus.forms z.1.1.2.1).target R
  F := (T.minus.forms z.1.1.2.1).target R

omit [NumberField f.π.F] in
/-- The block read off the four comparisons is checked by them. -/
theorem reads_see (hp : ∀ a, (T.plus.forms a).n = h) (hm : ∀ a, (T.minus.forms a).n = h)
    {Rp Rc : ℝ} (hRp : Rp ≠ 0) (hRc : Rc ≠ 0)
    (hw₁ : 5 * W₀ ≤ A * (T.plus.forms z.1.1.2.1).Z)
    (hw₂ : 5 * W₀ ≤ A * (T.minus.forms z.1.1.2.1).Z) :
    T.Reads R z Rp Rc W₀ A (T.see R z hp hm Rp Rc) :=
  ⟨T.plus.reads_see R z hp hRp hRc, T.minus.reads_see R z hm hRp hRc, hw₁, hw₂⟩

end Four

namespace Five

variable {w P d v R pool} {α σ : ℝ} (T : Five w P d v R pool n j α σ)

/-- The block read off the five comparisons at the sample. The loss list is renumbered by
`hl`; the internal list is the complex list of the internal test. -/
def see (hp : ∀ a, (T.lead.forms a).n = h) (hm : ∀ a, (T.internal.forms a).n = h)
    (hl : T.loss.len = h) (Rp Rc : ℝ) : Signed.Block h where
  receiver := ⟨fun i => Rp * (cap (T.lead.forms z.1.1.2.1) R T.lead.limit
      (finCongr (hp z.1.1.2.1).symm i) / (units (P.two w) n j).R),
    T.internal.seeReceiver z hm Rp⟩
  source := ⟨fun i => Rc * ((T.lead.source z.1.1.2.1).values (P.atArch w d v z)
      (finCongr (hp z.1.1.2.1).symm i) / (units (P.two w) n j).R),
    fun i => Rc * (T.loss.readings.arc (P.atArch w d v z) (finCongr hl.symm i) / T.loss.radius)⟩
  internal := T.internal.seeSource z hm Rc
  E := (T.lead.forms z.1.1.2.1).target R
  F := (T.internal.forms z.1.1.2.1).target R

omit [NumberField f.π.F] in
/-- The block read off the five comparisons is checked by them, when the sample is active
for the loss and the common readings of the loss are the complex list of the internal test. -/
theorem reads_see (hp : ∀ a, (T.lead.forms a).n = h) (hm : ∀ a, (T.internal.forms a).n = h)
    (hl : T.loss.len = h) {Rp Rc : ℝ} (hRp : Rp ≠ 0) (hRc : Rc ≠ 0)
    (ha : P.atArch w d v z ∈ T.loss.readings.active)
    (hc : Same (units (P.two w) n j).R T.loss.radius
      ((T.internal.source z.1.1.2.1).values (P.atArch w d v z))
      (T.loss.readings.common (P.atArch w d v z)))
    (hW : 0 < W₀) (hw₁ : 5 * W₀ ≤ A * T.lead.Z)
    (hw₂ : 5 * W₀ ≤ A * (T.lead.forms z.1.1.2.1).Z) (hw₃ : 5 * W₀ ≤ A * T.loss.Z)
    (hw₄ : 5 * W₀ ≤ A * (T.internal.forms z.1.1.2.1).Z) :
    T.Reads z Rp Rc W₀ A (T.see z hp hm hl Rp Rc) := by
  refine ⟨⟨rfl, Same.rescale hRp _ _, Same.rescale hRc _ _⟩,
    ⟨ha, Same.rescale hRc _ _, (Same.rescale hRc _ _).trans hc⟩,
    T.internal.reads_see R z hm hRp hRc, hW, hw₁, hw₂, hw₃, hw₄⟩

end Five

end
end SectionConjecture.LogBound.SignedSamples
