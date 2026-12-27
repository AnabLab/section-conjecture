import SectionConjecture.LogBound.TorusLevels.WitnessAxes
import SectionConjecture.LogBound.FullRows.PositiveTuple

/-!
# The positive H reading at the issued tuple

Trchoice 407–425. The time and error axes are fixed by the successful
matching. The remaining coordinates come from the internal row on
the lower torus. Thus one evaluation at this tuple suffices for any
presentation by bases, winding numbers and slots in the packet.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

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

variable {g ν hb pool block ρ hw gates cover u value}

/-- It is enough to check the convergent positive windows at the actual
assigned roots and shared coordinates, using the original lead slots
with zero winding. No choice is made for a second set of roots. -/
theorem FiveData.WitnessAxes.at_tuple {ψ : ρ.A ↪ block.L}
    {axis : gates.Shared → (g.internal z.1.1.2.1).L} {ε C' : ℝ}
    (ax : g.WitnessAxes ν block ρ gates ψ axis ε C')
    (tup : block.L → ℂ_[p]) (assigned : ∀ a, tup (ψ a) = ρ.a a)
    (lower : ∀ l : gates.Shared, tup l =
      ((g.five d pool ν hb).internal.receiver z.1.1.2.1).x (axis l) *
      ReceiverRows.restrict (g.internal z.1.1.2.1).slot (cover.lower u) (axis l) ^
        (((g.five d pool ν hb).internal.receiver z.1.1.2.1).wind (axis l) : ℕ))
    (price :
      (∀ c,
        let row := (block.rows c).mark true q
        let σ := ρ.σ.comp block.ι
        let ok := fun A : (Block row.M block.L block.K)ˣ =>
          AbsoluteM σ tup A.val ∧ AbsoluteM σ tup A.inv
        (∀ l, ok (row.gate l)) ∧ ok row.L₁ ∧ ok row.L₂) →
      ∃ (box : DenseValueField) (L : LocalPriceExtension p),
        ∀ c, (block.rows c).PositiveAt q box L (ρ.σ.comp block.ι) tup (fun _ => 0) block.slot
          (Parameters.atCharge (decode _ (z.1.2.2 ν g.u)) (congrArg (· * tick n) hw))
          (cover.lower u) (value c)) :
    g.WitnessWindows (z := z) ν hb pool block ρ hw gates cover u value := by
  refine FiveData.WitnessWindows.intro ax ?_
  intro x wind slot y F roots shared conv
  have h : tup = y := by
    funext l
    by_cases hit : ∃ a, ψ a = l
    · obtain ⟨a, rfl⟩ := hit
      exact (assigned a).trans (roots a).symm
    have outside : l ≠ gates.time ∧ l ∉ gates.errors := by
      refine ⟨fun e => hit ⟨ρ.time, ax.1.trans e.symm⟩, ?_⟩
      rw [ax.2.1]
      rintro ⟨a, _, rfl⟩
      exact hit ⟨a, rfl⟩
    exact (lower ⟨l, outside⟩).trans (shared ⟨l, outside⟩).symm
  obtain ⟨box, L, read⟩ := price (h.symm ▸ conv)
  refine ⟨box, L, fun c => (read c).congr_tuple ?_⟩
  funext l
  simp only [pow_zero, mul_one]
  exact congrFun h l

section Receiver

open LocalSplitting OperandSheets OperandSheets.HSlots

variable {Dg : OperandLetters.Design} {h' o n' d' : ℕ} [NeZero n'] [NeZero d'] {Λ : Type}
  [Fintype Λ] {m₀ : ℕ} {K α' charge : ℝ} {al : Allocation o d' Λ m₀ K α' charge}
  {Pr : HProgram Dg h' o n' d'} {rate bound : ℝ} {θ : ℂ_[p]}

variable (Rc : Receiver Pr al rate bound θ)

/-- Assemble the actual roots and the evaluated common coordinates
on the arc before using any order, strike, or cover of the lead. -/
def _root_.SectionConjecture.LogBound.OperandSheets.HSlots.Receiver.arcTuple
    (root : Option Λ → ℂ_[p]) (common : Pr.common.L → ℂ_[p]) (l : Pr.arc.L) : ℂ_[p] :=
  if h : l ∈ Set.range Rc.axis then root h.choose
  else common (Rc.shared.axis ⟨l, h⟩)

omit [HasFullValueGroup] [NeZero n'] [NeZero d'] in
theorem _root_.SectionConjecture.LogBound.OperandSheets.HSlots.Receiver.arcTuple_axis
    (root : Option Λ → ℂ_[p]) (common : Pr.common.L → ℂ_[p]) (l : Option Λ) :
    Rc.arcTuple root common (Rc.axis l) = root l := by
  have h : Rc.axis l ∈ Set.range Rc.axis := ⟨l, rfl⟩
  rw [Receiver.arcTuple, dite_eq_left h]
  exact congrArg root (Rc.axis.injective h.choose_spec)

omit [HasFullValueGroup] [NeZero n'] [NeZero d'] in
theorem _root_.SectionConjecture.LogBound.OperandSheets.HSlots.Receiver.arcTuple_shared
    (root : Option Λ → ℂ_[p]) (common : Pr.common.L → ℂ_[p])
    (l : {l : Pr.arc.L // l ∉ Set.range Rc.axis}) :
    Rc.arcTuple root common l = common (Rc.shared.axis l) := by
  rw [Receiver.arcTuple, dite_eq_right l.property]

omit [HasFullValueGroup] [NeZero n'] [NeZero d'] in
/-- The same assembled tuple meets both inputs of `WitnessAxes.at_tuple`
for the axes of `Receiver.witnessAxes`. -/
theorem _root_.SectionConjecture.LogBound.OperandSheets.HSlots.Receiver.arcTuple_at
    (ι : Pr.arc.L ≃ block.L) (κ : Pr.common.L ≃ (g.internal z.1.1.2.1).L)
    (ht : gates.time = ι (Rc.axis none))
    (herr : gates.errors = ι '' Set.range (Rc.axis ∘ some))
    (root : Option Λ → ℂ_[p]) (common : (g.internal z.1.1.2.1).L → ℂ_[p]) :
    let tup := Rc.arcTuple root (common ∘ κ) ∘ ι.symm
    (∀ l, tup ((Rc.axis.trans ι.toEmbedding) l) = root l) ∧
    (∀ l : gates.Shared, tup l = common (Rc.sharedAxis ι κ ht herr l)) := by
  intro tup
  constructor
  · intro l
    change Rc.arcTuple root (common ∘ κ) (ι.symm (ι (Rc.axis l))) = _
    rw [Equiv.symm_apply_apply, Receiver.arcTuple_axis]
  · intro l
    have free : ι.symm l.1 ∉ Set.range Rc.axis := by
      rintro ⟨(_ | a), h⟩
      · exact l.2.1 ((ι.eq_symm_apply.mp h).symm.trans ht.symm)
      · apply l.2.2
        apply (Set.ext_iff.1 herr l.1).2
        exact ⟨_, ⟨a, rfl⟩, ι.eq_symm_apply.mp h⟩
    exact Rc.arcTuple_shared root (common ∘ κ) ⟨_, free⟩

variable {Bc : Type} [Fintype Bc] [DecidableEq Bc] [DecidableEq Λ]
  {σ : qbar →+* ℂ_[p]} {actual trunc : Λ → ℂ_[p]} {root : Option Λ → ℂ_[p]}
  {htime : root none ^ (al.axes.e none : ℕ) = θ}
  {hroot : ∀ i, root (some i) ^ (al.axes.e (some i) : ℕ) = actual i - trunc i}

omit [NeZero n'] [NeZero d'] in
set_option maxHeartbeats 400000 in
/-- Use the original receiver, actual roots and the fixed price extension
of the pool. Each unpadded row is checked only at its own gates. -/
theorem _root_.SectionConjecture.LogBound.OperandSheets.HSlots.Receiver.issued_windows
    (ι : Pr.arc.L ≃ block.L) (κ : Pr.common.L ≃ (g.internal z.1.1.2.1).L)
    (ht : gates.time = ι (Rc.axis none))
    (herr : gates.errors = ι '' Set.range (Rc.axis ∘ some)) {ε : ℝ}
    (ax : g.WitnessAxes ν block (RootData.ofArc Bc σ θ al.axes.e actual trunc root htime hroot) gates
      (Rc.axis.trans ι.toEmbedding) (Rc.sharedAxis ι κ ht herr) ε bound)
    (price :
      let F := (g.five d pool ν hb).internal.receiver z.1.1.2.1
      let y := fun l => F.x l *
        ReceiverRows.restrict (g.internal z.1.1.2.1).slot (cover.lower u) l ^ (F.wind l : ℕ)
      let tup := Rc.arcTuple root (y ∘ κ) ∘ ι.symm
      ∀ c,
        let row := (block.rows c).mark true q
        let ok := fun A : (Block row.M block.L block.K)ˣ =>
          AbsoluteM (σ.comp block.ι) tup A.val ∧ AbsoluteM (σ.comp block.ι) tup A.inv
        (∀ l, ok (row.gate l)) → ok row.L₁ → ok row.L₂ →
        (block.rows c).PositiveAt q .full pool.deluge.lift (σ.comp block.ι) tup (fun _ => 0)
          block.slot (Parameters.atCharge (decode _ (z.1.2.2 ν g.u)) (congrArg (· * tick n) hw))
          (cover.lower u) (value c)) :
    g.WitnessWindows (z := z) ν hb pool block (RootData.ofArc Bc σ θ al.axes.e actual trunc root htime hroot) hw gates cover u value := by
  let F := (g.five d pool ν hb).internal.receiver z.1.1.2.1
  let y := fun l => F.x l *
    ReceiverRows.restrict (g.internal z.1.1.2.1).slot (cover.lower u) l ^ (F.wind l : ℕ)
  have h := Rc.arcTuple_at ι κ ht herr root y
  refine ax.at_tuple _ h.1 h.2 ?_
  intro conv
  exact ⟨.full, pool.deluge.lift, fun c => price c (conv c).1 (conv c).2.1 (conv c).2.2⟩

end Receiver

end MarkedCatalogue
end
end SectionConjecture.LogBound
