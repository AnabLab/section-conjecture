import SectionConjecture.LogBound.TorusLevels.DirectIssue
import SectionConjecture.LogBound.TorusLevels.IssuedCells
import SectionConjecture.LogBound.TorusLevels.PacketSpecialization

/-!
# The issued coordinate orders after striking and padding

The original unstruck labels still identify the entries of both row
families. On the common side use the actual copied internal row.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.HSlots

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison SignedSamples
open MarkedCatalogue

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h o : ℕ} {Λ : Type} {m₀ : ℕ}
    {K α charge : ℝ}

variable {q : ℝ} {N : ℕ}

/-- An identification of the evaluation coordinates on a marked row family. -/
structure MarkedLabel (B : MarkedRows hk b j h q o) {I : Type}
    (e : I → ℕ+) (S : I → ℝ) (slot : I → Fin o) (wind : I → ℕ+) (shift : I → Circle) where
  order : I ≃ B.L
  degree (i) : B.e (order i) = e i
  depth (i) : B.S (order i) = S i
  position (i) : B.slot (order i) = slot i
  winding (i) : B.wind (order i) = wind i
  phase (i) : B.shift (order i) = shift i

/-- The lead is unpadded. The internal row may have been copied. -/
structure Allocation.MarkedLabels (a : Allocation o 1 Λ m₀ K α charge)
    (lead : MarkedRows hk b j h q o) (common : MarkedRows hk b j N q o) where
  arc : MarkedLabel lead (Sum.elim a.axes.e a.slots.e) (Sum.elim a.axes.S a.slots.S)
    (Sum.elim a.axes.slot a.slots.slot) (Sum.elim a.axes.wind a.slots.wind)
    (Sum.elim a.axes.shift a.slots.shift)
  internal : MarkedLabel common a.slots.e a.slots.S a.slots.slot a.slots.wind a.slots.shift

end SectionConjecture.LogBound.OperandSheets.HSlots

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
local instance markedLabelLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance markedLabelDigit : Digit := ⟨2, Nat.prime_two⟩
local instance markedLabelArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)

variable {a} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}
  {Λ : Type} [Fintype Λ] {m₀ : ℕ} {charge : ℝ}

set_option maxHeartbeats 400000 in
/-- Use the original two axis orders at every strike of the issued H key. -/
def DirectIssue.markedLabels (v : a.DirectIssue U₁ lifts i hi P d Y Λ m₀ charge)
    {n j : ℕ} (hn : v.framed.issue.programs.start j ≤ n)
    (key : Presc (v.framed.issue.programs.alts j) (a.plan.mesh P j).mesh.Q (2 * f.π.a) d)
    (he : key.test = .H) (ℓ : P.Label) :
    (v.allocation n j hn key.ν key.alt).MarkedLabels
      ((v.operands.packet.arc hn key he).lead
        (v.framed.issue.programs.weight n j key.ν key.alt key.test) ℓ)
      ((v.framed.issue.programs.rows.five n j hn key he).internal ℓ) := by
  rcases key with ⟨ν, test, y, x, dir⟩
  change test = .H at he
  subst test
  let d₀ := v.labels n j hn ν y ℓ
  let l := d₀.arc
  let c := d₀.internal
  refine ⟨⟨l.order, l.degree, l.depth, l.position, l.winding, l.phase⟩, ?_⟩
  let b := v.framed.issue
  have h := b.blocks.internal_eq b.slices (b.blocks.prices b.slices b.depths)
    (a.ready i hi) a.bound hn ⟨ν, .H, y, x, dir⟩ rfl ℓ
  erw [h]
  exact ⟨c.order, c.degree, c.depth, c.position, c.winding, c.phase⟩

omit [NumberField f.π.F] [CharZero k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- The exponent on the copied H row is the one used for the time
depth in the allocation. The rate absorbs the unit rounding gap. -/
theorem DirectIssue.marked_scale (v : a.DirectIssue U₁ lifts i hi P d Y Λ m₀ charge)
    {n j : ℕ} (hn : v.framed.issue.programs.start j ≤ n)
    (key : Presc (v.framed.issue.programs.alts j) (a.plan.mesh P j).mesh.Q (2 * f.π.a) d)
    (he : key.test = .H) :
    let row := v.framed.issue.programs.rows.five n j hn key he
    (key.alt.1.val.val.1 : ℝ) = row.α ∧ 0 ≤ row.α ∧ 1 ≤ row.rate := by
  let b := v.framed.issue
  let inst := (b.blocks.gates b.slices).five (a.ready i hi) a.bound n j hn key he
  intro row
  have hα : (key.alt.1.val.val.1 : ℝ) = row.α := inst.alpha.symm
  have hr : row.rate = 5 * b.blocks.growth := inst.rate
  refine ⟨hα, ?_, ?_⟩
  · have hu : 0 < r.window.toBand.upper :=
      div_pos r.window.toBand.gamma.1 (by norm_num)
    have hl : 0 < r.window.toBand.lower := div_pos hu (by norm_num)
    exact (hl.le.trans key.alt.1.admitted.1.1).trans_eq hα
  · rw [hr]
    linarith [b.blocks.one]

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
end
