import SectionConjecture.LogBound.TorusLevels.MatchedCopies
import SectionConjecture.LogBound.OperandTests.Physical
import SectionConjecture.LogBound.TorusLevels.PacketCounts
import SectionConjecture.LogBound.TorusLevels.GateSequence

/-!
# The physical operand test on every matched cell

Proof-PrescribedRows §§7–9, Proof-BranchPrograms §5 and trchoice 406–425.
A cell of the matched menu has the set, lengths and prices of a cell
of the original menu, so the matched copies of `aligned_copied` are
available on every matched cell. The physical receiver and source
programs, with the pointwise comparisons on the aligned trials, their
weights and tails, then give `OperandTests.Physical` at the issued
copies, in both orders of every strike. The prices of a cell are the
program weights at each of its cloud indices. For the packet programs
of `packetCounts`, the common bound of `packetCounts.fits` installs the
menu, and the price of a cell is the weight of the issued pair of
terms at the window count of its raw index, in both orders.

At the retained reports, `PriceSequence.Issued.induction` eliminates
issuance as `ListData.Recovered.induction` does. For a gate sequence with
a physical matching rule, `GateSequence.issued_induction` identifies the
issued level with the augmented cloud of the packet programs and the
reports of their matched table, which are the reports of
`Prescribed.Strikes.matchedMenu`.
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
local instance issuedCellsSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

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


variable (φ : a.Matching pool cloud)

variable {a}
  {s₀ : a.rows.Strikes j η} {hr : a.rows.LossReads pool cloud}
  {sel : ℕ → ℕ}
  {u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
    ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}
  (e : (s₀.menu hr hsel hok hsq hf).Cell)

variable {L₀ : Request (2 * f.π.a) d → a.alts j → ℕ}
  (hp : ∀ ν y, 0 < L₀ ν y) (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀)
  (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test)

open Schanuel Schanuel.Presentation Schanuel.Pairing

local instance issuedCellsSound : Presentation.Sound := Presentation.Sound.holds
local instance issuedCellsLaws : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

/-- A cell of the matched menu, read in the original menu. The matching
changes neither the cell nor its lengths and prices. -/
def unmatchedCell {ψ : a.rows.Alignment pool cloud}
    (e' : (s₀.matchedMenu hr ψ hsel hok hsq hf).Cell) : (s₀.menu hr hsel hok hsq hf).Cell :=
  ⟨e'.S, e'.mem, e'.live, e'.n, e'.W, e'.length, e'.weight⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Every matched cell is the matched form of its original cell, with the
same set, lengths and weights. So `aligned_copied` applies to an
arbitrary matched cell, in both orders. -/
theorem matchedCell_unmatchedCell {ψ : a.rows.Alignment pool cloud}
    (e' : (s₀.matchedMenu hr ψ hsel hok hsq hf).Cell) :
    matchedCell (unmatchedCell e') ψ = e' :=
  rfl

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The price of a cell is the weight of the program, at any of its
cloud indices, for the alternative that the strikes chose. -/
theorem cell_price {l : ℕ} (hl : l ∈ e.S) :
    e.W ν k₀ = a.weight (sel (u.index l)) j ν (s₀.alt ν k₀) k₀ :=
  (e.weight l hl ν k₀).symm

variable {G₀ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j)}
  {w₀ : ∀ i ν, UnitGrid.Torus p (G₀.dim i ν)}

/-- **The physical operand test on a matched cell** (Proof-PrescribedRows
§§8–9, trchoice 407–425). Take the original receiver and source programs
at the stable physical length, with the term/weight identities, the
uniform decay of both programs and the pointwise comparisons on the
aligned physical trials in both orders. Then the issued copies of the
matched pair satisfy the physical operand test; the copy equalities
come from `aligned_copied`. The comparisons remain hypotheses. -/
def physicalTest {α β : Type} {f₁ f₂ : Term α} {x₁ x₂ : Term β} {P₁ D₁ : ℕ}
    [NeZero P₁] [NeZero D₁]
    (recv : Fin (L₀ ν (s₀.alt ν k₀)) → Reverse.Local f₁ f₂ P₁)
    (src : Fin (L₀ ν (s₀.alt ν k₀)) → Reverse.Arch x₁ x₂ D₁)
    (finite : 0 < ((matchedCell e (a.padded φ)).pair ν k₀).Rp)
    (infinite : 0 < ((matchedCell e (a.padded φ)).pair ν k₀).Rc)
    (same : Output.Family.weight f₁ f₂ P₁ = Output.Family.weight x₁ x₂ D₁)
    (price : e.W ν k₀ = Output.Family.weight f₁ f₂ P₁)
    (direct : ∀ q : (s₀.mesh ν k₀).mesh.Q, Nonempty (ValuedWindow.Rows G₀ j₀ w₀ ν k₀
      (alignedTrial φ e ν k₀ L₀ true q) (fun i => (recv i).forward) (fun i => (src i).forward)
      (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q)
      (((matchedCell e (a.padded φ)).pair ν k₀).Rc * q)))
    (inverse : ∀ q : (s₀.mesh ν k₀).mesh.Q, Nonempty (ValuedWindow.Rows G₀ j₀ w₀ ν k₀
      (alignedTrial φ e ν k₀ L₀ false q) (fun i => (recv i).backward)
      (fun i => (src i).backward)
      (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q)
      (((matchedCell e (a.padded φ)).pair ν k₀).Rc * q)))
    (tailP : ∃ i, ∀ k, WireDecay.Covered (((matchedCell e (a.padded φ)).pair ν k₀).tails i)
      ((matchedCell e (a.padded φ)).pair ν k₀).Rp (recv k).forward)
    (tailC : ∃ i, ∀ k, ArchDecay.Covered (((matchedCell e (a.padded φ)).pair ν k₀).tails i)
      ((matchedCell e (a.padded φ)).pair ν k₀).Rc (src k).forward) :
    OperandTests.Physical (copies e hp hL ν k₀) ((matchedCell e (a.padded φ)).pair ν k₀)
      G₀ w₀ ν where
  α := α
  β := β
  f := f₁
  g := f₂
  x := x₁
  y := x₂
  P := P₁
  D := D₁
  recv := recv
  src := src
  finite := finite
  infinite := infinite
  same := same
  plus _ := price
  minus _ := price
  direct q := aligned_copied φ e hp hL ν k₀ true q (direct q)
  inverse q := aligned_copied φ e hp hL ν k₀ false q (inverse q)
  tailP := tailP
  tailC := tailC

/-- The issued copies of one request at a given alternative. -/
def copiesAt (y : a.alts j) : WindowCopies (e.n ν) (L₀ ν y) :=
  WindowCopies.issued (hp ν) (issued_length e hL ν) y

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
theorem copies_eq_copiesAt : copies e hp hL ν k₀ = copiesAt e hp hL ν (s₀.alt ν k₀) :=
  rfl

/-- **One copy numbering for the tests.** When the strikes choose the
mode and copy `y₀` at the test `k₀`, its physical test uses the copies
at `y₀`. If the choice is the same at all five tests, they share one
copy numbering, as `RecoveredTables.MarkedTests.of_copies` requires. -/
def physicalAt {y₀ : a.alts j} (hy : s₀.alt ν k₀ = y₀)
    (h : OperandTests.Physical (copies e hp hL ν k₀) ((matchedCell e (a.padded φ)).pair ν k₀)
      G₀ w₀ ν) :
    OperandTests.Physical (copiesAt e hp hL ν y₀) ((matchedCell e (a.padded φ)).pair ν k₀)
      G₀ w₀ ν := by
  subst hy
  exact h

end WindowPrograms

namespace packetCounts

open Construction ProgramModes Volume

variable {g P} {hi : g.threshold ≤ i} {z : Regime}
  {V : Calendars r.window.toBand g.depth (r.round.k i) z}
  {T : ProgramTerms (2 * f.π.a) d g.Active} {b₀ : TraceBounds f.π.a} {C₀ : ℝ}
  (x : (g.packetCounts P hi V T).Gates P b₀ Y) (ht : b₀.Ready w.w r E D B U.W t i C₀)
  (hc : C₀ ≤ g.env.C) (hpr : x.Prices)
  {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The common bound of `packetCounts.fits` is the hypothesis of
`Prescribed.Strikes.menu` for the strikes of the packet programs. -/
theorem menu_fits (alt : Request (2 * f.π.a) d → LogBound.Test → g.Active)
    (I : Request (2 * f.π.a) d → LogBound.Test → Type)
    (tails : ∀ ν b, I ν b → Decay) (hη : 0 < η) (herr : g.error = η ^ 2 / 12)
    (hs : ∀ ν b t, (tails ν b t).start ≤ g.cutoff ∧
      (tails ν b t).bound g.cutoff ^ 2 ≤ 2 * g.error) :
    ∃ c₀, ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : (x.programs ht hc hpr).rows.start j ≤ n,
      ∀ z, Success cloud ((x.programs ht hc hpr).rows.series pool) j (n := n) z →
        ((x.programs ht hc hpr).strikes alt I tails hη herr hs).Fits
          (x.loss ht hc hpr (pool := pool) (cloud := cloud)) c₀ n hn := by
  obtain ⟨c₀, h⟩ := fits g P hi V T j x ht hc hpr pool cloud alt I tails hη herr hs le_rfl
  exact ⟨c₀, h.mono fun n hn _ hn' _ _ => hn hn'⟩

variable {x ht hc hpr} {s₀ : (x.programs ht hc hpr).rows.Strikes j η}
  {hr : (x.programs ht hc hpr).rows.LossReads pool cloud} {sel : ℕ → ℕ}
  {u : ((augmented cloud ((x.programs ht hc hpr).rows.series pool)).batch.stage.T.retain
    sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : (x.programs ht hc hpr).rows.start j ≤ n,
    ∀ z, Success cloud ((x.programs ht hc hpr).rows.series pool) j (n := n) z →
      s₀.Fits hr c₀ n hn}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- **Price equality on a cell of the packet menu.** At each cloud index
of the cell, its price is the weight of the issued pair of terms of the
chosen mode and copy, at the window count of the raw index, in both
orders (`packetCounts.price`). -/
theorem cell_weight (e : (s₀.menu hr hsel hok hsq hf).Cell) (ν : Request (2 * f.π.a) d)
    (k₀ : LogBound.Test) {l : ℕ} (hl : l ∈ e.S) :
    let n := sel (u.index l)
    let y := s₀.alt ν k₀
    let q := T.pair n j ν y k₀
    e.W ν k₀ = Output.Family.weight q.2.1 q.2.2 (((V y.1).raw j).window n : ℕ) ∧
    e.W ν k₀ = Output.Family.weight q.2.2 q.2.1 (((V y.1).raw j).window n : ℕ) := by
  have h := WindowPrograms.cell_price e ν k₀ hl
  obtain ⟨h₁, h₂⟩ := price g P hi V T j ν (s₀.alt ν k₀) k₀ (sel (u.index l))
  exact ⟨h.trans h₁, h.trans h₂⟩

end packetCounts
end PricePlan

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance issuedCellsDigit : Digit := ⟨2, Nat.prime_two⟩
local instance issuedCellsArena : Arena.Facts := Arena.Facts.holds

section Retained

variable {U : Opens D} {w : Working U} {z₀ : Regime} {a : PreparedPlan r E B t w z₀}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w.w.q}

/-- The packet programs of the gate data at one accurate packet, with the
original unsigned blocks, exactly as `PreparedPlan.catalogue` installs them
through `PricePlan.ofGates`. -/
abbrev PreparedPlan.Entries.programs (e : a.Entries i hi P d Y) :
    a.plan.WindowPrograms P d Y :=
  (e.blocks.gates e.slices).programs (a.ready i hi) a.bound (e.blocks.prices e.slices e.depths)

end Retained

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)} {z₀ : Regime}

namespace GateSequence

variable (b : GateSequence r E B t d Y H w z₀)

variable (L hv place pair he) in
/-- A physical matching rule (`WindowPrograms.Matching`) for the packet
programs at every accurate packet and family of centres of every list, on
the marked cloud of those centres. -/
abbrev PhysicalMatching :=
  ∀ n i (hi : (b.lists n).plan.threshold ≤ i) (ha : Accurate r D (b.lists n).plan.watch i)
    (P : Packet r E D B (O n).W t i (w n).w.q) (C : ∀ a : P.Label, Centre P a H),
    let _ := place.valuation
    let l := (b.lists n).plan.list ((b.lists n).catalogue L hv place pair he (b.entries n))
    (b.entries n i hi ha P C).programs.Matching place.phases
      (baseLevel (l.base i P C).level C l.order pair).cloud

/-- The receiver matchings of a physical rule on the actual tables. The
same geometric bijection is registered at every repetition
(`WindowPrograms.padded`). -/
def toMatching (φ : b.PhysicalMatching L hv place pair he) : b.Matching L hv place pair he :=
  fun n i hi ha P C =>
    let _ := place.valuation
    Prescribed.matching _ ((b.entries n i hi ha P C).programs.padded (φ n i hi ha P C))

end GateSequence

namespace PriceSequence

variable {g : PriceSequence r E B t d place pair L hv he w} {q : Selected g.data}
  {ha : r.Affine} {sel : ℕ → ℕ → ℕ → ℕ}
  {u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule} {j : ℕ}

/-- **Eliminate issuance at the retained reports.** The retained level,
thinning and outcome may be replaced by the level issued at the centres of
the two frame estimates, for any packet and family of centres of the list at
the retained depth. The outcomes then live on the augmented marked cloud of
that level. As in `ListData.Recovered.induction`, no probe labels or
observations are transported. -/
theorem Issued.induction {M : g.modesAt q u₀ j} (h : g.Issued q u₀ j M)
    {R : ∀ (v : Level r E B t d Y (g.data (u₀.depth (j + 2))).frame.plan
        (q.lists.index (u₀.index (j + 2)) (u₀.depth (j + 2)))) (t₁ : ℕ → ℕ),
      (v.stage.T.retain t₁).experiment.Outcome → Prop}
    (step : ∀ (ht : (g.data (u₀.depth (j + 2))).threshold ≤
          q.lists.index (u₀.index (j + 2)) (u₀.depth (j + 2)))
        (hw : Accurate r D (g.data (u₀.depth (j + 2))).watch
          (q.lists.index (u₀.index (j + 2)) (u₀.depth (j + 2))))
        (P : Packet r E D B (O (u₀.depth (j + 2))).W t
          (q.lists.index (u₀.index (j + 2)) (u₀.depth (j + 2))) (w (u₀.depth (j + 2))).w.q)
        (C : ∀ a : P.Label, Centre P a H),
        let v := (g.data (u₀.depth (j + 2))).level
          (q.lists.index (u₀.index (j + 2)) (u₀.depth (j + 2))) ht hw P C
        ∀ t₁ (u₁ : (v.stage.T.retain t₁).experiment.Outcome), StrictMono t₁ →
          (∀ᶠ l in u₁.cloud, IsSquare (t₁ (u₁.index l) + 1)) →
          (g.data (u₀.depth (j + 2))).Matched v t₁ u₁ C → R v t₁ u₁) :
    R (retained u₀ j) (thin u₀ j) (result u₀ j) := by
  obtain ⟨ht₁, hsq, C, ⟨ht, hw, he, -⟩, hC⟩ := h
  have transfer (P : Packet r E D B (O (u₀.depth (j + 2))).W t
        (q.lists.index (u₀.index (j + 2)) (u₀.depth (j + 2))) (w (u₀.depth (j + 2))).w.q)
      (C : ∀ a : P.Label, Centre P a H) (v)
      (he : (g.data _).level _ ht hw P C = v) :
      ∀ t₁ (u₁ : (v.stage.T.retain t₁).experiment.Outcome), StrictMono t₁ →
        (∀ᶠ l in u₁.cloud, IsSquare (t₁ (u₁.index l) + 1)) →
        (g.data _).Matched v t₁ u₁ (congrArg Level.pkt he ▸ C) → R v t₁ u₁ := by
    cases he
    exact step ht hw P C
  exact transfer _ C _ he _ _ ht₁ hsq hC

end PriceSequence

namespace GateSequence

variable {b : GateSequence r E B t d Y H w z₀} {φ : b.PhysicalMatching L hv place pair he}
  {q : Selected (b.priced L hv place pair he (b.toMatching φ)).data}
  {ha : r.Affine} {sel : ℕ → ℕ → ℕ → ℕ}
  {u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule} {j : ℕ}

/-- **The retained reports are the matched packet tables.** After a
physical matching rule is installed, an issued retained level may be
replaced by the level of the packet programs at any accurate packet and
family of centres. Its cloud is the augmented marked cloud of their series
and its reports are those of the matched prescribed table, exactly the
reports of `Prescribed.Strikes.matchedMenu` for the alignment
`WindowPrograms.padded`. There `packetCounts.menu_fits` installs the menu,
`packetCounts.cell_weight` gives the price equality on each cell, and
`unmatchedCell` with `physicalTest` turns physical rows into both orders of
every strike. -/
theorem issued_induction {M} (h : (b.priced L hv place pair he (b.toMatching φ)).Issued q u₀ j M)
    {R : ∀ (v : Level r E B t d Y
        ((b.priced L hv place pair he (b.toMatching φ)).data (u₀.depth (j + 2))).frame.plan
        (q.lists.index (u₀.index (j + 2)) (u₀.depth (j + 2)))) (t₁ : ℕ → ℕ),
      (v.stage.T.retain t₁).experiment.Outcome → Prop}
    (step : ∀ (ht : (b.lists (u₀.depth (j + 2))).plan.threshold ≤
          q.lists.index (u₀.index (j + 2)) (u₀.depth (j + 2)))
        (hw : Accurate r D (b.lists (u₀.depth (j + 2))).plan.watch
          (q.lists.index (u₀.index (j + 2)) (u₀.depth (j + 2))))
        (P : Packet r E D B (O (u₀.depth (j + 2))).W t
          (q.lists.index (u₀.index (j + 2)) (u₀.depth (j + 2))) (w (u₀.depth (j + 2))).w.q)
        (C : ∀ a : P.Label, Centre P a H),
        let _ := place.valuation
        let n := u₀.depth (j + 2)
        let i := q.lists.index (u₀.index (j + 2)) n
        let dn := (b.priced L hv place pair he (b.toMatching φ)).data n
        let x := (b.entries n i ht hw P C).programs
        let c := (baseLevel (dn.base i P C).level C dn.order pair).cloud
        let hr := (x.priced L hv place pair he C).loss
        let v : Level r E B t d Y dn.frame.plan i :=
          ⟨P, dn.params i P, augmented c (x.rows.series place.phases),
            ((x.rows.table place.phases c hr).matched
              (Prescribed.matching hr (x.padded (φ n i ht hw P C)))).reports⟩
        ∀ t₁ (u₁ : (v.stage.T.retain t₁).experiment.Outcome), StrictMono t₁ →
          (∀ᶠ l in u₁.cloud, IsSquare (t₁ (u₁.index l) + 1)) →
          dn.Matched v t₁ u₁ C → R v t₁ u₁) :
    R (retained u₀ j) (thin u₀ j) (result u₀ j) :=
  h.induction (R := R) fun ht hw P C t₁ u₁ h₁ h₂ h₃ => step ht hw P C t₁ u₁ h₁ h₂ h₃

end GateSequence
end
end SectionConjecture.LogBound.TorusLevels
