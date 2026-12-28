import SectionConjecture.LogBound.TorusLevels.EventChoices

/-!
# The actual receiver of the chosen witness

The permutation alone forgets the place used to choose the roots.
Keep the evaluation homomorphism with the assignment and read it
at the same success that fixes the permutation.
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
local instance receiverPinSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace WindowPrograms

attribute [local instance] finite

variable {g P} (a : g.WindowPrograms P d Y)

open Volume

variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

open Flags RecoveredTables Prescribed.Strikes

open Projection.Geometry AffinePackets.Graph.Extensions

/-- Evidence required of the two original walks and the chosen roots.
This predicate can refer to the whole issued geometry. It sees only
the label and the receiver at this request, before any strike or order. -/
def EventTest :=
  ∀ j n, a.start j ≤ n → ∀ (ν : Request (2 * f.π.a) d) (y : a.alts j)
    (l : P.Label) (φ : qbar →+* ℂ_[p]),
    φ.comp (subq P.point.C.sample.s.L) ∈ P.readings.event l (fun t => ν.exp t) →
      LocalSplitting.SuccessWitness p (a.len n j ν y) → Prop

variable {a}

/-- The roots use the receiver that realizes this event. -/
def EventWitness.Pinned (u : a.EventWitness) : Prop :=
  ∀ j n hn ν y l φ hφ, (u j n hn ν y l φ hφ).R.σ = φ

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The selected roots use the receiver of this request at this label. -/
theorem EventWitness.Pinned.read_eq {u : a.EventWitness} (pin : u.Pinned)
    {j n : ℕ} (hn : a.start j ≤ n) (ν : Request (2 * f.π.a) d) (y : a.alts j) {z}
    (hz : Success cloud (a.rows.series pool) j (n := n) z) :
    (u.read hn ν y hz).R.σ = z.1.1.2.2.2 ν :=
  pin j n hn ν y _ _ (P.record w.w d hz.1.1 ν)

namespace EventTest

/-- Each issued event separately has a witness at its own embedding. -/
def Supplied (T : a.EventTest) : Prop :=
  ∀ j n hn ν y l φ hφ, ∃ w, T j n hn ν y l φ hφ w ∧ w.R.σ = φ

/-- One assignment realizes all the prescribed tests. -/
def Holds (T : a.EventTest) (u : a.EventWitness) : Prop :=
  ∀ j n hn ν y l φ hφ, T j n hn ν y l φ hφ (u j n hn ν y l φ hφ)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [HasFullValueGroup] in
theorem choose {T : a.EventTest} (h : T.Supplied) :
    ∃ u : a.EventWitness, u.Pinned ∧ T.Holds u := by
  refine ⟨fun j n hn ν y l φ hφ => (h j n hn ν y l φ hφ).choose, ?_, ?_⟩
  · exact fun j n hn ν y l φ hφ => (h j n hn ν y l φ hφ).choose_spec.2
  · exact fun j n hn ν y l φ hφ => (h j n hn ν y l φ hφ).choose_spec.1

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Use the event at the observed label of the actual success. -/
theorem Holds.read {T : a.EventTest} {u : a.EventWitness} (h : T.Holds u)
    {j n : ℕ} (hn : a.start j ≤ n) (ν : Request (2 * f.π.a) d) (y : a.alts j) {z}
    (hz : Success cloud (a.rows.series pool) j (n := n) z) :
    T j n hn ν y z.1.1.2.1 (z.1.1.2.2.2 ν) (P.record w.w d hz.1.1 ν) (u.read hn ν y hz) :=
  h j n hn ν y _ _ (P.record w.w d hz.1.1 ν)

end EventTest
end WindowPrograms
end PricePlan

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance receiverPinDigit : Digit := ⟨2, Nat.prime_two⟩
local instance receiverPinArena : Arena.Facts := Arena.Facts.holds
variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)} {z₀ : Regime}

namespace GateSequence

variable (b : GateSequence r E B t d Y H w z₀)

/-- One pin for each actual receiver assignment. -/
def EventChoices.Pinned {b : GateSequence r E B t d Y H w z₀}
    (v : b.EventChoices) : Prop :=
  ∀ n i hi ha P C, (v n i hi ha P C).Pinned

/-- The tests retained with the framing of one issue. -/
abbrev EventTests :=
  ∀ n i (hi : (b.lists n).plan.threshold ≤ i) (ha : Accurate r D (b.lists n).plan.watch i)
    (P : Packet r E D B (O n).W t i (w n).w.q) (C : ∀ a : P.Label, Centre P a H),
    (b.entries n i hi ha P C).programs.EventTest

variable {b}

def EventTests.Supplied (T : b.EventTests) : Prop :=
  ∀ n i hi ha P C, (T n i hi ha P C).Supplied

def EventTests.Holds (T : b.EventTests) (v : b.EventChoices) : Prop :=
  ∀ n i hi ha P C, (T n i hi ha P C).Holds (v n i hi ha P C)

omit [Algebra.IsAlgebraic ℚ k] [Finite σ] [Finite ρ] [NumberField f.π.F] in
theorem EventTests.choose {T : b.EventTests} (h : T.Supplied) :
    ∃ v : b.EventChoices, v.Pinned ∧ T.Holds v := by
  refine ⟨fun n i hi ha P C =>
      (PricePlan.WindowPrograms.EventTest.choose (h n i hi ha P C)).choose, ?_, ?_⟩
  · exact fun n i hi ha P C =>
      (PricePlan.WindowPrograms.EventTest.choose (h n i hi ha P C)).choose_spec.1
  · exact fun n i hi ha P C =>
      (PricePlan.WindowPrograms.EventTest.choose (h n i hi ha P C)).choose_spec.2

end GateSequence
end
end SectionConjecture.LogBound.TorusLevels
