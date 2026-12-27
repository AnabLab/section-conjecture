import SectionConjecture.LogBound.TorusLevels.WitnessPacket
import SectionConjecture.LogBound.TorusLevels.IssuedReceiver

/-!
# The axis hypotheses of the H reading from the issued receiver

Doubt 4b in #3672; part of #2130 (F7) and #2120, on the way to `gate_lists` (#2098, F9/G9 at H).

Trchoice 407–425, trperiod 854 and 978, Proof-InternalSpecialization §§1, 6–8.
`FiveData.WitnessWindows` asks for an embedding of the time and error axes of the matching witness
into the lead block, a map of the shared axes into the internal row, and twelve conditions on
them, before the physical reading. At the issued H programs these come from the issued receiver
(`OperandSheets.HSlots.Receiver`, from `ErrorBounds.receiver`) and the actual roots `z'` of
`ActualPairs`: the time and error axes are the left summand of the arc expansion, the shared
axes enter both expansions by `Sum.inr`, the time is marked by the charge of the rule, and the
error depths and corrections are bounded with one exponent `ε`.

* `LocalSplitting.RootData.ofArc`: the root data of a tuple `z'` on the time and error axes
  `Option Λ`, with time power `θ` and error powers actual minus truncated entries (the two root
  identities of `ActualPairs`).
* `MarkedCatalogue.FiveData.WitnessAxes`, `MarkedCatalogue.FiveData.WitnessReading`: the twelve
  axis conditions and the physical reading of `FiveData.WitnessWindows`;
  `FiveData.WitnessWindows.intro`, their conjunction gives the window identity.
* `OperandSheets.HSlots.Receiver.sharedAxis`, `OperandSheets.HSlots.Receiver.witnessAxes`: the
  shared axes of the lead gates in the internal row, and the axis conditions at the issued
  receiver.

Still to be supplied at the application (worker-1): the identification of the unpadded lead block
and the internal row with the two expansions of the issued program (`ι`, `κ`, by `Equiv.refl` if
definitional), of the lead gates with the local costs (`gates.time`, `gates.errors`), the
exponent bound `bound ≤ k ^ ε` (`ErrorBounds.power`), and the physical reading.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

namespace LocalSplitting

open OAI.NumberTheory.Transcendence

variable {p : ℕ} [Fact p.Prime]

/-- **The root data of an arc tuple** (Proof-InternalSpecialization §1): the time and error axes
`Option Λ` (time `none`), the common axes `B`, the embedding `σ`, the root orders `eJ`, the
receiver time `θ`, the actual entries and their truncations on the error axes, and the tuple `z'`
whose time root is a root of `θ` and whose error roots are roots of the actual minus the
truncated entries. These are the two root identities of `ActualPairs`. -/
def RootData.ofArc {Λ : Type} [Fintype Λ] [DecidableEq Λ] (B : Type) [Fintype B] [DecidableEq B]
    (σ : qbar →+* ℂ_[p]) (θ : ℂ_[p]) (eJ : Option Λ → ℕ+) (actual trunc : Λ → ℂ_[p])
    (z' : Option Λ → ℂ_[p]) (htime : z' none ^ (eJ none : ℕ) = θ)
    (herr : ∀ e, z' (some e) ^ (eJ (some e) : ℕ) = actual e - trunc e) : RootData p where
  A := Option Λ
  B := B
  σ := σ
  time := none
  order := eJ
  θ := θ
  actual x := x.elim 0 actual
  trunc x := x.elim 0 trunc
  a := z'
  pow_time := htime
  pow_error := by
    rintro (_ | e) h
    · exact (h rfl).elim
    · exact herr e

end LocalSplitting

open OAI.NumberTheory.Transcendence
open PeriodBounds ExactCosts Arith VolumeComparison
open PadicSchanuel.LocalWeights Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags Flags.PhaseTests PeriodBoxes Sampling

namespace MarkedCatalogue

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
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags SignedSamples RowAssembly
attribute [local instance] MarkedRows.field MarkedRows.number MarkedRows.fintype

variable {w P d v R} [HasFullValueGroup]
  {z : v.Point p P.Label (Request (2 * f.π.a) d) n}
  {M H : ℕ} {q A : ℝ}

open PriceBounds MarkedRows
attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited
variable {env : Envelope} {δ C : ℝ} {Q : Finset ℚ}

open Construction Planning OperandTests

open VolumeComparison.Puiseux FullRows
open scoped Classical

variable {h len N : ℕ}

variable (g : FiveData w P v R n j h q A)
    (ν : Request (2 * f.π.a) d) (hb : 3 ≤ n) (pool : Fountain p)
    (block : MarkedRows (P.two w) n j len q (v.ordinary + v.privateDim))
    (ρ : LocalSplitting.RootData p)
    (hw : v.weight g.u = (r.round.k i : ℝ) ^ g.α)
    (gates : block.LeadGates r.window.toBand g.σ g.rate g.count ⟨p, Fact.out⟩ Q C (z.1.1.2.2.2 ν))
    (cover : Hubs.RootCover p (v.ordinary + v.privateDim) N)
    (u : UnitGrid.Torus p N) (value : Fin len → ℝ)

/-- **The axis conditions of the H reading** (the conditions of `FiveData.WitnessWindows` before
the physical reading): the time and error axes of the witness `ρ` name the time and the errors of
the lead gates, with the root orders of `ρ`; the shared axes map into the internal row with the
same root orders and depths; the time depth read at `k ^ α` marks the receiver time within the
rate; the error depths are at most `C' k` with `C' ≤ k ^ ε`, and the corrections are within
`exp (-k ^ (1 + ε))`. -/
def FiveData.WitnessAxes (ψ : ρ.A ↪ block.L) (axis : gates.Shared → (g.internal z.1.1.2.1).L)
    (ε C' : ℝ) : Prop :=
  ψ ρ.time = gates.time ∧ gates.errors = ψ '' {a | a ≠ ρ.time} ∧
    (∀ a, block.e (ψ a) = ρ.order a) ∧
    (∀ x, (g.internal z.1.1.2.1).e (axis x) = block.e x) ∧
    (∀ x, (g.internal z.1.1.2.1).S (axis x) = block.S x) ∧
    ρ.θ ≠ 0 ∧
    block.S gates.time / (r.round.k i : ℝ) ^ g.α ≤ -Real.log ‖ρ.θ‖ ∧
    -Real.log ‖ρ.θ‖ ≤ block.S gates.time / (r.round.k i : ℝ) ^ g.α + g.rate ∧
    C' ≤ (r.round.k i : ℝ) ^ ε ∧ 0 ≤ g.α ∧
    (∀ x ∈ gates.errors, block.S x ≤ C' * r.round.k i) ∧
    (∀ a, a ≠ ρ.time →
      ‖ρ.actual a - ρ.trunc a‖ ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + ε))))

/-- **The physical reading of the H reading** (the last condition of `FiveData.WitnessWindows`):
wherever the tuple has the roots of `ρ` on the time and error axes, the internal receiver on the
shared axes, and all gates converge, the positive price holds. -/
def FiveData.WitnessReading (ψ : ρ.A ↪ block.L)
    (axis : gates.Shared → (g.internal z.1.1.2.1).L) : Prop :=
  ∀ (x : block.L → ℂ_[p]) (wind : block.L → ℕ) (slot : block.L → Fin N),
    let y := fun j => x j * ReceiverRows.restrict slot u j ^ wind j
    let F := (g.five d pool ν hb).internal.receiver z.1.1.2.1
    (∀ a, y (ψ a) = ρ.a a) →
    (∀ l : gates.Shared, y l = F.x (axis l) *
      ReceiverRows.restrict (g.internal z.1.1.2.1).slot (cover.lower u) (axis l) ^
        (F.wind (axis l) : ℕ)) →
    (∀ c,
      let row := (block.rows c).mark true q
      let σ := ρ.σ.comp block.ι
      let ok := fun A : (Block row.M block.L block.K)ˣ =>
        AbsoluteM σ y A.val ∧ AbsoluteM σ y A.inv
      (∀ l, ok (row.gate l)) ∧ ok row.L₁ ∧ ok row.L₂) →
    ∃ (box : DenseValueField) (L : LocalPriceExtension p),
      ∀ c, (block.rows c).PositiveAt q box L (ρ.σ.comp block.ι) x wind slot
        (Parameters.atCharge (decode _ (z.1.2.2 ν g.u)) (congrArg (· * tick n) hw))
        u (value c)

variable {g ν hb pool block ρ hw gates cover u value}

/-- The axis conditions and the physical reading at the same axes give the window identity. -/
theorem FiveData.WitnessWindows.intro {ψ : ρ.A ↪ block.L}
    {axis : gates.Shared → (g.internal z.1.1.2.1).L} {ε C' : ℝ}
    (ax : g.WitnessAxes ν block ρ gates ψ axis ε C')
    (read : g.WitnessReading ν hb pool block ρ hw gates cover u value ψ axis) :
    g.WitnessWindows (z := z) ν hb pool block ρ hw gates cover u value := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := ax
  exact ⟨ψ, axis, ε, C', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, read⟩

section Receiver

open LocalSplitting OperandSheets OperandSheets.HSlots

variable {Dg : OperandLetters.Design} {h' o n' d' : ℕ} [NeZero n'] [NeZero d'] {Λ : Type}
  [Fintype Λ] {m₀ : ℕ} {K α' charge : ℝ} {al : Allocation o d' Λ m₀ K α' charge}
  {Pr : HProgram Dg h' o n' d'} {rate bound : ℝ} {θ : ℂ_[p]}

/-- **The shared axes of the lead gates in the internal row** at the issued receiver: the lead
block is the arc expansion and the internal row the common expansion (up to `ι`, `κ`), the time
of the gates is the time axis and their errors the error axes of the receiver. An axis of the lead
gates outside the time and errors is outside the time and error axes, so it has its partner in
the common expansion (`SharedTime.axis`). -/
def _root_.SectionConjecture.LogBound.OperandSheets.HSlots.Receiver.sharedAxis
    (Rc : Receiver Pr al rate bound θ) (ι : Pr.arc.L ≃ block.L)
    (κ : Pr.common.L ≃ (g.internal z.1.1.2.1).L) (ht : gates.time = ι (Rc.axis none))
    (herr : gates.errors = ι '' Set.range (Rc.axis ∘ some)) :
    gates.Shared → (g.internal z.1.1.2.1).L := fun l =>
  κ (Rc.shared.axis ⟨ι.symm l.1, by
    rintro ⟨(_ | e), hx⟩
    · have h : ι (Rc.axis none) = l.1 := by rw [hx, Equiv.apply_symm_apply]
      exact l.2.1 (h.symm.trans ht.symm)
    · have h : l.1 ∈ ι '' Set.range (Rc.axis ∘ some) :=
        ⟨Rc.axis (some e), ⟨e, rfl⟩, by rw [hx, Equiv.apply_symm_apply]⟩
      exact l.2.2 ((Set.ext_iff.1 herr l.1).2 h)⟩)

omit [HasFullValueGroup] [NeZero n'] [NeZero d'] in
/-- **The axis conditions of the H reading at the issued receiver** (doubt 4b). Let the lead block
be the arc expansion of the issued program and the internal row its common expansion, up to the
identifications `ι`, `κ` (the identity at the issued data), with the time of the lead gates the
time axis of the receiver and their errors its error axes. Let the scale of the allocation be
`k` and its exponent `α`, with the rate of the receiver at most the rate of the data. Take the
actual roots `z'` of `ActualPairs` with the root orders of the allocation, the receiver time `θ`
(nonzero, `ArcInput.time_ne`) and the actual corrections within `exp (-k ^ (1 + ε))`. Then the
time and error axes of the receiver and its shared axes satisfy the axis conditions, with the
error constant `bound` of the receiver. -/
theorem _root_.SectionConjecture.LogBound.OperandSheets.HSlots.Receiver.witnessAxes
    (Rc : Receiver Pr al rate bound θ) (ι : Pr.arc.L ≃ block.L)
    (hιe : ∀ l, block.e (ι l) = Pr.arc.e l) (hιS : ∀ l, block.S (ι l) = Pr.arc.S l)
    (κ : Pr.common.L ≃ (g.internal z.1.1.2.1).L)
    (hκe : ∀ l, (g.internal z.1.1.2.1).e (κ l) = Pr.common.e l)
    (hκS : ∀ l, (g.internal z.1.1.2.1).S (κ l) = Pr.common.S l)
    (ht : gates.time = ι (Rc.axis none)) (herr : gates.errors = ι '' Set.range (Rc.axis ∘ some))
    (hK : K = r.round.k i) (hα : α' = g.α) (hrate : rate ≤ g.rate) (hne : θ ≠ 0) {ε : ℝ}
    (hbound : bound ≤ (r.round.k i : ℝ) ^ ε) (ha : 0 ≤ g.α)
    (Bc : Type) [Fintype Bc] [DecidableEq Bc] [DecidableEq Λ] (σ : qbar →+* ℂ_[p])
    (actual trunc : Λ → ℂ_[p]) (z' : Option Λ → ℂ_[p])
    (htime : z' none ^ (al.axes.e none : ℕ) = θ)
    (hroot : ∀ e, z' (some e) ^ (al.axes.e (some e) : ℕ) = actual e - trunc e)
    (hdeep : ∀ e, ‖actual e - trunc e‖ ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + ε)))) :
    g.WitnessAxes ν block (RootData.ofArc Bc σ θ al.axes.e actual trunc z' htime hroot) gates
      (Rc.axis.trans ι.toEmbedding) (Rc.sharedAxis ι κ ht herr) ε bound := by
  subst hK hα
  have hS₀ : block.S gates.time = Pr.arc.S (Rc.axis none) := by rw [ht, hιS]
  refine ⟨ht.symm, ?_, fun a => (hιe _).trans (Rc.orders a), fun x => ?_, fun x => ?_, hne, ?_,
    ?_, hbound, ha, ?_, ?_⟩
  · rw [herr]
    ext x
    constructor
    · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
      exact ⟨some e, Option.some_ne_none e, rfl⟩
    · rintro ⟨(_ | e), h, rfl⟩
      · exact (h rfl).elim
      · exact ⟨_, ⟨e, rfl⟩, rfl⟩
  · have h := hιe (ι.symm x.1)
    rw [Equiv.apply_symm_apply] at h
    exact (hκe _).trans ((Rc.shared.he _).trans h.symm)
  · have h := hιS (ι.symm x.1)
    rw [Equiv.apply_symm_apply] at h
    exact (hκS _).trans ((Rc.shared.hS _).trans h.symm)
  · rw [hS₀]
    exact Rc.shared.hlo_le
  · change -Real.log ‖θ‖ ≤ _
    rw [hS₀]
    linarith [Rc.shared.hhi]
  · intro x hx
    rw [herr] at hx
    obtain ⟨_, ⟨e, rfl⟩, rfl⟩ := hx
    rw [hιS]
    exact Rc.errors _ ⟨e, rfl⟩
  · rintro (_ | e) h
    · exact (h rfl).elim
    · exact hdeep e

end Receiver

end MarkedCatalogue

end

end SectionConjecture.LogBound
