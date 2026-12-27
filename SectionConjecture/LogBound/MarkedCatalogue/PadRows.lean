import SectionConjecture.LogBound.MarkedCatalogue.ArcFits
import SectionConjecture.LogBound.MarkedCatalogue.CopyTrace
import SectionConjecture.LogBound.MarkedCatalogue.TraceEntries

/-!
# Common lengths in the prescribed catalogue

Section 23.8 and Proof-PrescribedRows §§5, 8–9. At fixed packet,
centres, replica and cloud level make all the alternatives of
one request equally long. Copy the two negative readings along
with their trace witness, and keep the program weight and fees.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples.MarkedRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation PriceRows FullRows CostedLists
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h N : ℕ} {q : ℝ} {o : ℕ}
  (B : MarkedRows hk b j h q o) (c : WindowCopies N h)

/-- Repeat the unsigned marked rows before forming either suite.
There are no new variables, slots, winds, shifts or root orders. -/
def pad : MarkedRows hk b j N q o where
  L := B.L
  K := B.K
  e := B.e
  ι := B.ι
  S := B.S
  N := B.N
  Z := B.Z
  one := B.one
  s := B.s
  t := B.t
  R := B.R
  pos := c.pos
  rows := B.rows ∘ c.index
  bounded ε i := B.bounded ε (c.index i)
  slot := B.slot
  wind := B.wind
  shift := B.shift

theorem commonBudget_pad {env : Envelope} {M H rate σ : ℝ} :
    (B.pad c).CommonBudget env M H rate σ ↔ B.CommonBudget env M H rate σ := Iff.rfl

end
end SectionConjecture.LogBound.SignedSamples.MarkedRows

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

variable [Algebra f.π.F ℂ]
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
open SignedSamples

variable {w P v R} {h N : ℕ} {q W₀ : ℝ}

namespace SignedSamples

variable (T : Loss w P v R n)

/-- Repeat the atlas and both observations of the trace. The cost is
unchanged, since both endpoint means are unchanged separately. -/
def Loss.pad (c : WindowCopies N T.len) : Loss w P v R n where
  len := N
  pos := ⟨c.pos.ne'⟩
  readings := c.readings T.readings
  slots := T.slots
  region := T.region
  radius := T.radius
  K := T.K
  L := T.L
  bound := T.bound
  nonneg := T.nonneg
  Z := T.Z
  factor := T.factor
  witness := T.witness.pad c
  measurable := by rw [c.loss]; exact T.measurable

theorem Loss.fits_pad (c : WindowCopies N T.len) {env : Envelope} {σ : ℝ} :
    (T.pad c).Fits env σ ↔ T.Fits env σ := Iff.rfl

variable (lead internal : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim))

/-- The entries observed at the marked embedding are exactly the
copies in the trace witness. -/
theorem traceReadings_pad (c : WindowCopies N h) :
    traceReadings w P v (fun a => (lead a).pad c) (fun a => (internal a).pad c) =
      c.readings (traceReadings w P v lead internal) := rfl

variable {lead internal}

theorem Loss.OnRows.pad {T : Loss w P v R n} (ht : T.OnRows lead internal)
    (c : WindowCopies N h) (eq : T.len = h) :
    (T.pad (eq.symm ▸ c)).OnRows (fun a => (lead a).pad c) (fun a => (internal a).pad c) := by
  subst h
  refine ⟨ht.1, rfl, ?_⟩
  rw [traceReadings_pad]
  exact heq_of_eq (congrArg c.readings (eq_of_heq ht.2.2))

end SignedSamples

namespace MarkedCatalogue

/-- Both signs use the same repetition and original program weight. -/
def FourData.pad (x : FourData w P v n j h q W₀) (c : WindowCopies N h) :
    FourData w P v n j N q W₀ where
  rows a := (x.rows a).pad c
  u := x.u
  one := x.one
  allowance := x.allowance
  fee := x.fee

/-- The entire five-term comparison, including the registered trace. -/
def FiveData.pad (x : FiveData w P v R n j h q W₀) (c : WindowCopies N h) :
    FiveData w P v R n j N q W₀ where
  lead a := (x.lead a).pad c
  internal a := (x.internal a).pad c
  α := x.α
  σ := x.σ
  Z := x.Z
  nonneg := x.nonneg
  count := x.count
  one_le_count := x.one_le_count
  rate := x.rate
  loss := x.loss.pad (x.loss_len.symm ▸ c)
  loss_len := rfl
  u := x.u
  one := x.one
  allowance := x.allowance
  fee_lead := x.fee_lead
  fee_forms := x.fee_forms
  fee_loss := x.fee_loss
  fee_internal := x.fee_internal

variable (x₀ : FiveData w P v R n j h q W₀) (c₀ : WindowCopies N h)

theorem FiveData.onRows_pad (ht : x₀.loss.OnRows x₀.lead x₀.internal) :
    (x₀.pad c₀).loss.OnRows (x₀.pad c₀).lead (x₀.pad c₀).internal :=
  ht.pad c₀ x₀.loss_len

theorem FiveData.arcBudget_pad {env : Envelope} {M : ℝ} :
    (x₀.pad c₀).ArcBudget env M ↔ x₀.ArcBudget env M := Iff.rfl

end MarkedCatalogue
end
end SectionConjecture.LogBound
