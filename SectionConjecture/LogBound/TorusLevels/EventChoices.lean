import SectionConjecture.LogBound.LocalSplitting.FixedRoots
import SectionConjecture.LogBound.MarkedDraws.Readings

/-!
# Physical matching from the issued receiver event

A successful sample supplies precisely the event of the observed label
and receiver. The geometric construction may use the actual event, the
key and its two orders. No choice depends on a strike, direction or
later retained menu. We keep the witness giving each permutation.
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
local instance receiverEventSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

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

/-- Input from the construction of the roots and the two ordered lists
at the observed label. The receiver sees only its own restriction. -/
def EventWitness :=
  ∀ j n, a.start j ≤ n → ∀ (ν : Request (2 * f.π.a) d) (y : a.alts j)
    (l : P.Label) (w : qbar →+* ℂ_[p]),
    w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event l (fun t => ν.exp t) →
      LocalSplitting.SuccessWitness p (a.len n j ν y)

variable {a}

/-- Keep both original positions on every successful draw. -/
def EventWitness.read (u : a.EventWitness) {j n : ℕ} (hn : a.start j ≤ n)
    (ν : Request (2 * f.π.a) d) (y : a.alts j) {z}
    (hz : Success cloud (a.rows.series pool) j (n := n) z) :
    LocalSplitting.SuccessWitness p (a.len n j ν y) :=
  u j n hn ν y z.1.1.2.1 (z.1.1.2.2.2 ν) (P.record w.w d hz.1.1 ν)

/-- There is no exceptional choice of alternative or further selection here. -/
def EventWitness.lists (u : a.EventWitness) (pool : Fountain p)
    (cloud : Cloud w.w P d (g.params i P) Y N) : a.SuccessLists pool cloud :=
  successListsOf (fun _ _ _ _ _ _ _ => True) fun _ _ hn ν y _ hz _ =>
    u.read hn ν y hz

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Read the permutation and the matched window on the two lists of
the actual witness, before any replication of the positions. -/
theorem EventWitness.positions (u : a.EventWitness) (φ : a.Matching pool cloud)
    (hφ : (u.lists pool cloud).Realizes φ) {j n : ℕ} (hn : a.start j ≤ n)
    (ν : Request (2 * f.π.a) d) (y : a.alts j) {z}
    (hz : Success cloud (a.rows.series pool) j (n := n) z) :
    let v := u.read hn ν y hz
    φ j n hn ν y z hz = v.lists.forward ∧
      ∀ i, v.ob (φ j n hn ν y z hz i) =
        (LocalSplitting.listMatch v.lists.ha v.lists.hb (v.oa i).1, (v.oa i).2) :=
  (hφ j n hn ν y z hz).1 trivial

end WindowPrograms
end PricePlan


open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance receiverEventDigit : Digit := ⟨2, Nat.prime_two⟩
local instance receiverEventArena : Arena.Facts := Arena.Facts.holds
variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)} {z₀ : Regime}

namespace GateSequence

variable (b : GateSequence r E B t d Y H w z₀)


/-- Choose the receiver data at issue time as a function of its own event.
The level, packet and original two orders remain available. -/
abbrev EventChoices :=
  ∀ n i (hi : (b.lists n).plan.threshold ≤ i) (ha : Accurate r D (b.lists n).plan.watch i)
    (P : Packet r E D B (O n).W t i (w n).w.q) (C : ∀ a : P.Label, Centre P a H),
    (b.entries n i hi ha P C).programs.EventWitness

variable {b}

variable (L hv place pair he) in
/-- The very lists passed to the receiver comparison at every live cell. -/
def EventChoices.lists (v : b.EventChoices) : b.ReceiverLists L hv place pair he :=
  fun n i hi ha P C =>
    let _ := place.valuation
    (v n i hi ha P C).lists place.phases _

variable (L hv place pair he) in
/-- The physical order is common to every later schedule. In particular,
the returned proof is on the lists calculated from the event witnesses. -/
theorem EventChoices.matched (v : b.EventChoices) :
    ∃ φ : b.PhysicalMatching L hv place pair he,
      ∀ n i hi ha P C,
        let _ := place.valuation
        (v.lists L hv place pair he n i hi ha P C).Realizes (φ n i hi ha P C) :=
  b.physicalMatching_of_lists (v.lists L hv place pair he)

end GateSequence
end
end SectionConjecture.LogBound.TorusLevels
