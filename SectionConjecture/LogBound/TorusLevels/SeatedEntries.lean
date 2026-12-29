import SectionConjecture.LogBound.TorusLevels.IssuedPanel
import SectionConjecture.LogBound.SeedEstimates.SeatedIssue

/-!
# The ordinary entries issued at their reserved seats

Trchoice 6–28 and 348–425 (the order of choices in Theorem 19.1). The formats of the seats are
reserved first (`FramePages.seatFormat`); the ordinary occurrences are then issued, each on a
page prepared at the format of its tag (`SeedEstimates.M5.SeatRecord`); the sample comes last.
`IssuedEntries.Seated` says this of every occurrence of issued entries, and `OrdinarySeated` is
what the producer of the ordinary banks records: issued entries whose actual banks are those of
the origin, with the plans of their extensions (`IssuedEntries.Planned`) and seated issues.
-/

set_option autoImplicit false



noncomputable section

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
local instance seatedEntriesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance seatedEntriesDigit : Digit := ⟨2, Nat.prime_two⟩
local instance seatedEntriesArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric



namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres OperandCosts
open PriceChange.RoleSlots

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)

variable {a} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}

namespace DirectCommon

variable (c : a.DirectCommon U₁ lifts i hi P d)

open SeedEstimates.ArchSlice

variable {c} {κ J α : ℝ} {Sd : Type} {hall : Sd → MarkedSystems.Hall}
  {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
  {levels : Request (2 * f.π.a) d → a.plan.Active → Sd → ℕ}
  {reserved : Request (2 * f.π.a) d → a.plan.Active → ∀ τ : LogBound.Test,
    τ ≠ LogBound.Test.H → P.Label → EntryPrograms κ J α → Prop}


attribute [local instance] OAI.AlgebraicGeometry.ZilberPink.Tangent.Edge.current

variable (Fp : SeedEstimates.FramePages) {hr dr : ℕ} {bb : Scales.Band} {δ₀ Bc₀ L₀ : ℝ}
  {hδ₀ : 0 < δ₀} {hB₀ : 0 ≤ Bc₀} (res : Fp.formats.Reservation hr dr bb hδ₀ hB₀ L₀)

local notation "acc₀" => Book.accuracy (PassiveWindows.allowance (δ₀ / 100) Bc₀ / 4 / 2)
  (5 * Request.count hr dr)

/-- **The issued entries are seated** (trchoice 6–28 and 348–425): every ordinary occurrence of
the entries `x`, at the scale `ws ^ 2`, has the record of its seat at issue
(`SeedEstimates.M5.SeatRecord`), at the format reserved for the tag of its reading. -/
def IssuedEntries.Seated {ws : ℕ}
    {reserved : Request (2 * f.π.a) d → a.plan.Active → ∀ τ : LogBound.Test,
      τ ≠ LogBound.Test.H → P.Label → EntryPrograms ((ws ^ 2 : ℕ) : ℝ) res.J acc₀ → Prop}
    (x : c.IssuedEntries ((ws ^ 2 : ℕ) : ℝ) res.J acc₀ frames levels reserved)
    (tag : Request (2 * f.π.a) d → a.plan.Active → ∀ τ : LogBound.Test,
      τ ≠ LogBound.Test.H → P.Label → Fp.Z)
    {N : ℕ} {det : Fp.Z → ℕ} (large : ∀ z b, Fp.N z b ≤ N ∧ Fp.bound z b ≤ det z)
    (hmax : ℕ) : Prop :=
  ∀ ν y τ (hτ : τ ≠ LogBound.Test.H) ℓ l,
    Nonempty (SeedEstimates.M5.SeatRecord Fp res (tag ν y τ hτ ℓ) (large _) hmax
      ((x.reading ν y τ hτ ℓ).occ l))

variable (c) in
/-- **What the producer of the ordinary banks records** (trchoice 6–28 and 348–425; the
predicate `OrdOk` of the seed designs): issued entries on the ledger's `frames` at the `levels`,
at a scale `ws ^ 2`, whose actual banks are those of the origin `g`, with the plans of their
extensions, and with every occurrence issued at the format reserved for its tag. The formats are
reserved before the occurrences are issued, and the sample comes after both. -/
def OrdinarySeated {o : c.Ordinary} (g : c.Origin o)
    (tag : Request (2 * f.π.a) d → a.plan.Active → ∀ τ : LogBound.Test,
      τ ≠ LogBound.Test.H → P.Label → Fp.Z)
    {N : ℕ} {det : Fp.Z → ℕ} (large : ∀ z b, Fp.N z b ≤ N ∧ Fp.bound z b ≤ det z)
    (hmax : ℕ) : Prop :=
  ∃ (ws : ℕ) (reserved : Request (2 * f.π.a) d → a.plan.Active → ∀ τ : LogBound.Test,
      τ ≠ LogBound.Test.H → P.Label → EntryPrograms ((ws ^ 2 : ℕ) : ℝ) res.J acc₀ → Prop)
    (x : c.IssuedEntries ((ws ^ 2 : ℕ) : ℝ) res.J acc₀ frames levels reserved),
    x.actual = g.actual ∧ Nonempty x.Planned ∧ x.Seated Fp res tag large hmax

end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
end
