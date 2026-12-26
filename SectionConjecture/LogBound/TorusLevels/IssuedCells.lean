import SectionConjecture.LogBound.TorusLevels.MatchedCopies
import SectionConjecture.LogBound.OperandTests.Physical
import SectionConjecture.LogBound.TorusLevels.PacketCounts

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
end
end SectionConjecture.LogBound.TorusLevels
