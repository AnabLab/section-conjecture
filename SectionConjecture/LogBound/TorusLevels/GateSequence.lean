import SectionConjecture.LogBound.TorusLevels.PreparedPlan
import SectionConjecture.LogBound.TorusLevels.PriceSequence

/-!
# From marked gate data to the actual retained programmes

Proof-PrescribedRows §§1, 6–9 and Proof-Selection §4.
Recover the exact packet numbering after selection. Existence
of another enumeration with the same powers would lose information
when distinct alternatives have the same receiver exponent.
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
local instance gateSequenceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance gateSequenceDigit : Digit := ⟨2, Nat.prime_two⟩
local instance gateSequenceArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

/-- The physical input to the arithmetic selection, before forming
the signed comparisons and moving price estimates. -/
structure GateSequence (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t d : ℕ) (Y : Roof qbar Set.univ)
    (H : D.ListOnOpen z A.rate A.field A.exponent) (w : ∀ j, Working (O j)) (z₀ : Regime) where
  lists : ∀ j, PreparedPlan r E B t (w j) z₀
  grows : Tendsto (fun j => (lists j).plan.depth) atTop atTop
  entries : ∀ j, (lists j).Family H d Y

variable {z₀ : Regime}

variable (place pair L hv he) in
/-- Install receiver matchings on the catalogues made from the given
gates. Their values may depend on the successful embedding. -/
abbrev GateSequence.Matching (b : GateSequence r E B t d Y H w z₀) :=
  ∀ j, ((b.lists j).plan.list
    ((b.lists j).catalogue L hv place pair he (b.entries j))).Matching

variable (place pair L hv he) in
/-- The lists and all their tables come from one choice of entries. -/
def GateSequence.priced (b : GateSequence r E B t d Y H w z₀)
    (φ : b.Matching L hv place pair he) :
    PriceSequence r E B t d place pair L hv he w where
  plans j := (b.lists j).plan
  grows := b.grows
  catalogue j := (b.lists j).catalogue L hv place pair he (b.entries j)
  matching := φ

namespace PriceSequence

variable (g : PriceSequence r E B t d place pair L hv he w)
  (q : Selected g.data) {ha : r.Affine} {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)

abbrev modesAt (j : ℕ) :=
  ProgramModes (retained u₀ j).params r.window.toBand (g.plans (u₀.depth (j + 2))).depth
    ((Register.schedule u₀ r.round).scale j ^ 2)

/-- Identify the retained catalogue and the programme positions
together, at the very centres of the two frame estimates. -/
def Issued (j : ℕ) (M : g.modesAt q u₀ j) : Prop :=
  let n := u₀.depth (j + 2)
  let i := q.lists.index (u₀.index (j + 2)) n
  let v := retained u₀ j
  StrictMono (thin u₀ j) ∧ (∀ᶠ l in (result u₀ j).cloud,
    IsSquare (thin u₀ j ((result u₀ j).index l) + 1)) ∧
  ∃ C : ∀ l : v.pkt.Label, Centre v.pkt l H,
    (∃ ht hw, (g.data n).level i ht hw v.pkt C = v ∧
      HEq M ((g.plans n).modes v.pkt ht)) ∧
    (g.data n).Matched v (thin u₀ j) (result u₀ j) C

private theorem carry {v v' : Parameters} {k k' N : ℕ} {B : Band}
    (hv : v = v') (hk : k = k') (M : ProgramModes v B N k) :
    ∃ M' : ProgramModes v' B N k', HEq M' M := by
  cases hv
  cases hk
  exact ⟨M, HEq.rfl⟩

/-- All orders and positions are transported along the level
equality. No injectivity of the weight function is used. -/
theorem issued (hs : (design ha q.costs z₀).plan.Selected sel)
    (X : MarkedAgreement.Plan s c A) (hi : X.Included E)
    (hk : Contains E L.ground.field) (hg : ∀ n, (O n).W ⊆ X.guard D) :
    ∃ M : ∀ j, g.modesAt q u₀ j, ∀ j, g.Issued q u₀ j (M j) := by
  apply Classical.axiomOfChoice
  intro j
  let n := u₀.depth (j + 2)
  let v := retained u₀ j
  obtain ⟨C, hp, ⟨ht', hw, h⟩, hc⟩ := same (g.data n) v X hi hk (hg _) (q.satisfies _ _ _)
  have hp' : (g.plans n).params _ v.pkt = v.params := hp.symm
  obtain ⟨M, hM⟩ := carry hp' (RowAssembly.Lists.scale u₀ j) ((g.plans n).modes v.pkt ht')
  exact ⟨M, (hs _ _ (u₀.valid (j + 2))).1, retained_isSquare q hs u₀ j,
    C, ⟨ht', hw, h, hM⟩, hc _ _⟩

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
