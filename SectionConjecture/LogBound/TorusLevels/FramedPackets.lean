import SectionConjecture.LogBound.JointPlan.Centres.IssuedFrames
import SectionConjecture.LogBound.TorusLevels.IssuedSlots
import SectionConjecture.LogBound.TorusLevels.OperandPairs

/-!
# Issuing gate blocks indexed by the original frames

Trchoice 348–405. Fix the five designs and all frame algebras on each
packet first. Use those degrees in the operand lengths, then compile
the actual ordered blocks. Selection can use only this table.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance frameTableLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance frameTableDigit : Digit := ⟨2, Nat.prime_two⟩
local instance frameTableArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PreparedPlan

open OperandLetters

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)
  {E₁ : Type} [CommRing E₁] [Nontrivial E₁]

/-- One full product of finite frame covers per request and alternative.
The common and arc sides will number their points over paired lifts. -/
structure FramesAt (E₁ : Type) [CommRing E₁] (h d : ℕ) (A : Type) where
  J : Request h d → A → Type
  [finite : ∀ ν y, Fintype (J ν y)]
  F : ∀ ν y, J ν y → Type
  [ring : ∀ ν y j, CommRing (F ν y j)]
  [algebra : ∀ ν y j, Algebra E₁ (F ν y j)]
  [free : ∀ ν y j, Module.Free E₁ (F ν y j)]
  [finiteModule : ∀ ν y j, Module.Finite E₁ (F ν y j)]
  [nonzero : ∀ ν y j, Nontrivial (F ν y j)]
  [etale : ∀ ν y j, Algebra.Etale E₁ (F ν y j)]
  five : Request h d → A → Five

attribute [local instance] FramesAt.finite FramesAt.ring FramesAt.algebra FramesAt.free
  FramesAt.finiteModule FramesAt.nonzero FramesAt.etale

/-- Count every tuple, before evaluating any of its sections. -/
def FramesAt.table {h d : ℕ} {A : Type} [Fintype A]
    (e : FramesAt E₁ h d A) (lifts : ℕ+) : FibreTable h d A :=
  FibreTable.ofCovers E₁ e.F e.five lifts

/-- Both orders and the uncorrected arc gates come from the same
unstruck operand pairs on the prescribed frame population. -/
structure Framed (E₁ : Type) [CommRing E₁] [Nontrivial E₁] (lifts : ℕ+) (i : ℕ)
    (hi : a.plan.threshold ≤ i) (P : Packet r E D B U.W t i w₁.w.q)
    (d : ℕ) (Y : Roof qbar Set.univ) where
  frame : FramesAt E₁ (2 * f.π.a) d a.plan.Active
  delay : ℕ → ℕ
  scale : 1 < (r.round.k i : ℝ)
  operands : a.plan.OperandPairs P hi (a.calendar i hi) ((frame.table lifts).terms delay scale)
  depths : operands.Depths
  slices : operands.packet.Covers Y a.trace

variable {a} {lifts : ℕ+} {hi : a.plan.threshold ≤ i}
  {P : Packet r E D B U.W t i w₁.w.q}

/-- Issue the five term pairs on the original alphabet. The gate
orders are those of OperandPairs.packet. -/
def Framed.issue (e : a.Framed E₁ lifts i hi P d Y) : a.Entries i hi P d Y :=
  ⟨(e.frame.table lifts).terms e.delay e.scale, e.operands.packet,
    e.operands.depths e.depths, e.slices⟩

end PreparedPlan

namespace GateSequence

variable {z₀ : Regime} {E₁ : Type} [CommRing E₁] [Nontrivial E₁] {lifts : ℕ+}

/-- An issuing family indexed by the original centres. No parameter
for a retained schedule or successful draw occurs here. -/
structure Framed (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t d : ℕ) (Y : Roof qbar Set.univ)
    (H : D.ListOnOpen z A.rate A.field A.exponent) (w : ∀ j, Working (O j)) (z₀ : Regime)
    (E₁ : Type) [CommRing E₁] [Nontrivial E₁] (lifts : ℕ+) where
  lists : ∀ j, PreparedPlan r E B t (w j) z₀
  grows : Tendsto (fun j => (lists j).plan.depth) atTop atTop
  entry : ∀ j i, ∀ hi : (lists j).plan.threshold ≤ i, Accurate r D (lists j).plan.watch i →
    ∀ P : Packet r E D B (O j).W t i (w j).w.q, (∀ a : P.Label, Centre P a H) →
      (lists j).Framed E₁ lifts i hi P d Y

variable (b₀ : Framed r E B t d Y H w z₀ E₁ lifts)

/-- Compile before choosing the rule for matching the receiver. -/
def Framed.issue : GateSequence r E B t d Y H w z₀ :=
  ⟨b₀.lists, b₀.grows, fun j i ht hw P C => (b₀.entry j i ht hw P C).issue⟩

variable (φ : b₀.issue.PhysicalMatching L hv place pair he)

/-- The actual issued table, including its term data and all delays,
satisfies the count hypothesis used in issued_layout. -/
theorem Framed.fibres :
    PriceSequence.Registers.Fibres _ (b₀.issue.registers φ) lifts := by
  intro j i ht hw P C
  let e := b₀.entry j i ht hw P C
  exact ⟨e.frame.table lifts, e.delay, e.scale, rfl, rfl⟩

namespace Framed

variable (q : Selected (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)).data)
  {ha : r.Affine} {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)).modesAt q u₀ i)
  (book : ∀ i, (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)).Receipt q u₀ i (M i))

/-- The unstruck input of an arbitrary retained packet, at the centres
identified by its receipt. -/
abbrev received (i : ℕ) :=
  b₀.entry (u₀.depth (i + 2)) (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
    (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres

/-- The frame table read after selection is the original table of the
issued operands. This includes the terms at every raw position. -/
theorem received_terms (i : ℕ) :
    let a := received b₀ φ q u₀ M book i
    PriceSequence.termsAt _ (b₀.issue.registers φ) q u₀ M book i =
      (a.frame.table lifts).terms a.delay a.scale := rfl

end Framed
end GateSequence

namespace PreparedPlan.Framed

open JointPlan.Centres JointPlan.Centres.LiftPairing LevelMarkings

attribute [local instance] FramesAt.finite FramesAt.ring FramesAt.algebra FramesAt.free
  FramesAt.finiteModule FramesAt.nonzero FramesAt.etale
  fibreFintype fibreNonempty

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime}
  {a : PreparedPlan r E B t w₁ z₀} {hi : a.plan.threshold ≤ i}
  {P : Packet r E D B U.W t i w₁.w.q}
  {S₁ E₁ K₁ L₁ : Type} [CommRing S₁] [CommRing E₁] [Algebra S₁ E₁] [Nontrivial E₁]
  [Module.Free S₁ E₁] [Module.Finite S₁ E₁] [Algebra.Etale S₁ E₁]
  [Field K₁] [IsAlgClosed K₁] [Field L₁] (p₁ : LiftPairing (S := S₁) E₁ K₁)
  (r₁ : ℕ)
  (e : a.Framed E₁ ⟨Module.finrank S₁ E₁, degree_pos (p₁.common r₁)⟩ i hi P d Y)
  (ν : Request (2 * f.π.a) d) (alt : a.plan.Active)

local notation "copies" => OperandLetters.FibreTable.copies
  (p₁.fullTable e.frame.F e.frame.five r₁) e.delay e.scale ν alt

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Recover the frame degree at the actual chosen alternative. The
hypothesis is the readback in PriceSequence.Indexed. -/
theorem count_at {n : ℕ+}
    (hn : (n : ℕ) = (e.issue.terms.marks 0 ν alt : ℕ) / Fintype.card (p₁.Γ r₁)) :
    n = copies := by
  apply Subtype.ext
  change (n : ℕ) = (e.issue.terms.marks 0 ν alt : ℕ) / Module.finrank S₁ E₁
  rw [hn, Sol.card]

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Read a slot such as copiedSlot on both halves of the actual
cover. The frames are fixed over the original field and the same
pair works at every embedding. -/
theorem frames_at {n : ℕ+}
    (hn : (n : ℕ) = (e.issue.terms.marks 0 ν alt : ℕ) / Fintype.card (p₁.Γ r₁))
    (slot : p₁.Γ r₁ × Fin n) :
    let c := fun x : p₁.Γ r₁ => x.toRingHom
    let d := fun x : p₁.Γ r₁ => (p₁.pair r₁ x).toRingHom
    let b := finCongr (congrArg Subtype.val (count_at p₁ r₁ e ν alt hn)) slot.2
    ∃ (f : Frames (e.frame.F ν alt) (c slot.1)) (g : Frames (e.frame.F ν alt) (d slot.1)),
      ∀ (v : K₁ →+* L₁) (j : e.frame.J ν alt) (z : e.frame.F ν alt j),
        p₁.sendFrames e.frame.F e.frame.five e.delay e.scale r₁ ν alt c slot.1 v b j z =
          v (f j z) ∧
        p₁.sendFrames e.frame.F e.frame.five e.delay e.scale r₁ ν alt d slot.1 v b j z =
          v (g j z) :=
  p₁.paired_frames e.frame.F e.frame.five e.delay e.scale r₁ ν slot.1 alt _

end PreparedPlan.Framed
end
end SectionConjecture.LogBound.TorusLevels
