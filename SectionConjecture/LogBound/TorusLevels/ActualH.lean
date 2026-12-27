import SectionConjecture.LogBound.LocalSplitting.FixedRoots
import SectionConjecture.LogBound.MarkedCatalogue.DirectedBlocks
import SectionConjecture.LogBound.TorusLevels.OperandPairs
import SectionConjecture.LogBound.MarkedCatalogue.CoverPrices

/-!
# The H programs read the marked-fibre cover over the sample

Doubt 4b in #3672; part of #2101 and #2130, on the way to `gate_lists` (#2098, F9/G9 at H).

trmean 190–268, trmark 193–220, Proof-BranchPrograms §5, Proof-InternalSpecialization §1. At a
success, the rows of the H programs are the rows with explicit point gates whose point gate at
each letter is the moving point gate of a walk through one level (`FullRows.PointLeaf.moving`),
read at the sheets of the position, times the scalar preparation of the letter at its window,
which both expansions share. The position
`i` of the common internal rows is the common element and window `wit.oa i`, the position `k` of
the arc lead rows is the arc element and window `wit.ob k`. The template of a gate (walk, deck
elements, modes, shears, seed, hub ports) depends on the window, the common lift and the letter,
never on the sheets; so the arc gate at an arc element and the common gate at its matched element
have the same template, and `LevelWitness.walk_frozen` compares them.

Without this tie the statement is nearly empty: a `SuccessWitness` never mentions the sample, and
trivial lists would satisfy `Nonempty SuccessWitness`.

* `LocalSplitting.LeafTemplate`: the template of one point gate of H, apart from the sheets;
  `LeafTemplate.arc`, `LeafTemplate.common`: its point leaves at an arc or a common family.
* `LocalSplitting.HLeaves`: the tie of a common internal and an arc lead block of marked rows to a
  witness.
* `WindowPrograms.ActualH`: one witness tying the H programs of every strike and order at the
  observed label of a success; `WindowPrograms.actualLists`, the receiver lists of
  `successListsOf` for a producer of `ActualH` at the live successes.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Pairing
open MarkedSystems HodgeBounds MarkedCharts MovingGates FourierGates TateSeeds SignedSamples
open PriceRows CostedLists PriceBounds Scales MarkedCatalogue
open scoped Classical

namespace LocalSplitting

variable {p : ℕ} [Fact p.Prime] {R : RootData p}

/-- **The template of one point gate of H** (`FullRows.PointLeaf.moving`), apart from the sheets:
the walk `pr` through the vertices of the level with the deck elements `g`, the action, modes,
jets and shears, the seed route and markings on the chart coordinates of the level, the
spectator registers, the hub ports and the template permutation. The arc and the common gate use
the same template (the shared seed and the deck convention, premises 3 and 4 of `FixedRoots`). -/
structure LeafTemplate (w : LevelWitness R) (n d : ℕ) (P : Type) where
  /-- The number of steps of the walk. -/
  k : ℕ
  /-- The walk through the vertices. -/
  pr : Fin (k + 1) → w.V
  /-- The deck element at each vertex. -/
  g : w.V → w.M.G
  /-- The labels of the moving gate. -/
  Lm : Type
  [fLm : Fintype Lm]
  [dLm : DecidableEq Lm]
  /-- The action on the labels. -/
  ρ : w.M.G → Equiv.Perm Lm
  /-- The modes. -/
  D : ℕ
  /-- The length of the intermediate jets. -/
  m : ℕ
  /-- The label permutations. -/
  shear : Fin (k + 1) → Equiv.Perm Lm
  /-- The labels of the seed gate. -/
  LS : Type
  [fLS : Fintype LS]
  [dLS : DecidableEq LS]
  /-- The action on the seed labels. -/
  ρS : w.M.G → Equiv.Perm LS
  /-- The modes of the seed. -/
  DS : ℕ
  /-- The length of the seed jets. -/
  mS : ℕ
  /-- The seed route. -/
  r : Route w.S LS
  /-- The seed markings. -/
  γS : r.Markings w.M w.U
  hγS : ∀ i y, (γS i).1 y ∈ (fibre w.U).Rooted
  /-- The spectator registers. -/
  Sp : Type
  [fSp : Fintype Sp]
  [dSp : DecidableEq Sp]
  /-- The hub ports. -/
  eM : Pump.Hub n d ((Lm × Bool × Fin D) × (LS × Bool × Fin DS)) × Sp ≃ P
  /-- The template permutation. -/
  τ : Equiv.Perm P

namespace LeafTemplate

attribute [instance] LeafTemplate.fLm LeafTemplate.dLm LeafTemplate.fLS LeafTemplate.dLS
  LeafTemplate.fSp LeafTemplate.dSp

variable {w : LevelWitness R} {n d : ℕ} {P : Type} (T : LeafTemplate w n d P) {L : Type}

/-- The arc point leaf of the template at an arc family: the moving gate of the arc markings
along the walk, after the arc substitution. -/
def arc (x : ∀ v, w.La v) (ψM : R.A ⊕ R.B ↪ L) (ψS : Unit ↪ L) : PointLeaf n d L P :=
  PointLeaf.moving n d w.s T.ρ T.D T.m T.shear (w.arcWalk T.pr T.g x)
    (w.arcWalk_rooted T.pr T.g x) w.U T.ρS T.DS T.mS T.r T.γS T.hγS ψM ψS T.eM T.τ

/-- The common point leaf of the template at a common family: the moving gate of the common
markings along the same walk, after the common substitution. -/
def common (y : ∀ v, w.Lb v) (ψM : R.B ↪ L) (ψS : Unit ↪ L) : PointLeaf n d L P :=
  PointLeaf.moving n d w.s' T.ρ T.D T.m T.shear (w.commonWalk T.pr T.g y)
    (w.commonWalk_rooted T.pr T.g y) w.U T.ρS T.DS T.mS T.r T.γS T.hγS ψM ψS T.eM T.τ

end LeafTemplate

/-- **`m` rows over one number field**, with the variables, root orders, embedding and the budget
of the point gates: the rows of a block of marked rows (`RowFamily.ofMarked`) or of a gate block
(`RowFamily.ofBlock`). -/
structure RowFamily (m : ℕ) where
  /-- The variables. -/
  L : Type
  [fintype : Fintype L]
  /-- The number field of the coefficients. -/
  K : Type
  [field : Field K]
  [number : NumberField K]
  /-- The root orders of the variables. -/
  e : L → ℕ+
  /-- The embedding of the coefficients. -/
  ι : K →+* qbar
  /-- The budget of the point gates. -/
  s : GrowthBudget K e
  /-- The rows. -/
  rows : Fin m → RowData L K

namespace RowFamily

attribute [instance] fintype field number

variable {m : ℕ}

/-- The same family, each row changed by `f`. -/
def map (F : RowFamily m) (f : RowData F.L F.K → RowData F.L F.K) : RowFamily m :=
  ⟨F.L, F.K, F.e, F.ι, F.s, fun i => f (F.rows i)⟩

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number
  GateBlock.fintype GateBlock.field GateBlock.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j o : ℕ} {q M : ℝ}

/-- The rows of a block of marked rows. -/
def ofMarked (C : MarkedRows hk b j m q o) : RowFamily m :=
  ⟨C.L, C.K, C.e, C.ι, C.s, C.rows⟩

/-- The rows of a gate block. -/
def ofBlock (g : GateBlock hk b j m o M) : RowFamily m :=
  ⟨g.L, g.K, g.e, g.ι, g.s, g.rows⟩

/-- Marking a gate block keeps its rows. -/
theorem ofMarked_marked (g : GateBlock hk b j m o M) (A W : ℝ) {x : ℝ} (hx : |x| ≤ M) :
    ofMarked (g.marked A W hx) = ofBlock g :=
  rfl

/-- Compiling a block in one order reverses its rows in the reverse order and rounds them; the
cap keeps them. -/
theorem ofBlock_compile (p : ℕ) [Fact p.Prime] {R : ℕ} {E : Envelope} {δ : ℝ} (hδ : 0 < δ)
    (x : GateBlock.AtPrice hk b j m o (M + δ / (units hk b j).R) E R) (dir : Bool) :
    ofBlock (GateBlock.AtPrice.compile p hδ x dir).gates =
      (ofBlock x.block).map fun r => (if dir then r else r.reverse).rounded p δ :=
  rfl

end RowFamily

/-- The shape of the H rows at one window: the port layout, the letters, the references and their
preparation permutations. The common internal row and the arc lead row at matched positions have
this shape; only their point gates depend on the sheets. -/
structure RowShape where
  /-- The port layout. -/
  M : PortLayout
  /-- The letters (placement addresses of the gated copies). -/
  I : Type
  /-- The references. -/
  J : Type
  /-- The preparation permutations of the references. -/
  τ : J → Equiv.Perm M.port
  /-- The scalar preparation permutations of the letters (`OperandSheets.Placement.point`). -/
  π : I → Equiv.Perm M.port

namespace RowShape

variable (S : RowShape) {L K : Type} [Fintype L] [Field K] [NumberField K] (js jc : L) (n d : ℕ)
  [NeZero n] [NeZero d] (ι : K →+* qbar) {ζ : K} (h : IsPrimitiveRoot ζ d)

/-- **The row reads the leaves**: on the shape `S`, the point gate of the letter `c` is the point
gate of `leaf c` prepared by `S.π c`, as in `OperandSheets.Placement.point` (with `S.π = 1` this is
`FullRows.RowData.ofLeaves`), with any operands, last gates, present and future ports, flags and
fills. -/
def Reads (leaf : S.I → PointLeaf n d L S.M.port) (r : RowData L K) : Prop :=
  ∃ (u v : Term (Atom S.I S.J)) (L₁ L₂ : (Block S.M L K)ˣ) (present future : Set S.M.port)
    (Y : Finset ℝ) (hY : Y.Nonempty) (C₁ C₂ : ℝ),
    r = ⟨S.M, S.I, S.J, u, v,
      fun c => (leaf c).point js jc n d ι h * glPerm (Puiseux L K) (S.π c), S.τ, L₁, L₂, present,
      future, Y, hY, C₁, C₂⟩

variable {S js jc n d ι h} {leaf : S.I → PointLeaf n d L S.M.port} {r : RowData L K}

omit [Fintype L] [NumberField K] in
/-- Reversing the two operands keeps the leaves. -/
theorem Reads.reverse (hr : S.Reads js jc n d ι h leaf r) :
    S.Reads js jc n d ι h leaf r.reverse := by
  obtain ⟨u, v, L₁, L₂, pr, fu, Y, hY, C₁, C₂, rfl⟩ := hr
  exact ⟨v, u, L₂, L₁, pr, fu, Y, hY, C₂, C₁, rfl⟩

omit [Fintype L] [NumberField K] in
/-- Rounding the shifts and fills keeps the leaves. -/
theorem Reads.rounded (hr : S.Reads js jc n d ι h leaf r) (p : ℕ) (δ : ℝ) :
    S.Reads js jc n d ι h leaf (r.rounded p δ) := by
  obtain ⟨u, v, L₁, L₂, pr, fu, Y, hY, C₁, C₂, rfl⟩ := hr
  exact ⟨alignTerm p δ u, alignTerm p δ v, L₁, L₂, pr, fu, Y, hY,
    align p δ C₁, align p δ C₂, rfl⟩

omit [Fintype L] [NumberField K] in
/-- Compiling in either order keeps the leaves. -/
theorem Reads.compiled (hr : S.Reads js jc n d ι h leaf r) (p : ℕ) (δ : ℝ) (dir : Bool) :
    S.Reads js jc n d ι h leaf ((if dir then r else r.reverse).rounded p δ) := by
  cases dir
  · exact hr.reverse.rounded p δ
  · exact hr.rounded p δ

end RowShape

/-- **The H rows read the sheets of a witness.** For the rows `C` of a common internal block and
the rows `A` of an arc lead block: the shape and, at each letter, the level and the template of its
point gate, by window (and common lift); on each side the variables `js`, `jc`, the root of unity
and one renaming of the axes and the cusp variable. The common row at `i` is the row with explicit
point gates of the common leaves at the sheets of `wit.oa i`; the arc row at `k` is that of the arc
leaves at the sheets of `wit.ob k`, with the template of the paired common lift. Both use the
preparations of the shape at the window. Both are stored for the point budgets of their blocks.
This identifies the point gates only. With the shared axes of the two expansions (#3787), the image
of the common root of unity, the convergence and the identification of the actual lists and tuple,
`LevelWitness.walk_frozen` gives the hypothesis `hV` of `FullRows.compiled_minus_eq_marked` at
`physicalOrder`, through `SuccessWitness.forward_eq`. -/
structure HLeaves {m : ℕ} (wit : SuccessWitness p m) (C A : RowFamily m) (n d : ℕ) [NeZero n]
    [NeZero d] where
  /-- The shape at each window. -/
  shape : Fin wit.windows → RowShape
  /-- The level of each letter. -/
  lev : ∀ v, (shape v).I → wit.Λ
  /-- The template of each letter, at each common lift. -/
  tmpl : ∀ v (o : wit.Ob) c, LeafTemplate (wit.level o (lev v c)) n d (shape v).M.port
  /-- The variables of the sampling and the cusp on the common side. -/
  js : C.L
  jc : C.L
  ζ : C.K
  hζ : IsPrimitiveRoot ζ d
  /-- The common axes and the cusp variable among the variables of the common block. -/
  ψb : wit.R.B ↪ C.L
  ψSb : Unit ↪ C.L
  /-- The variables of the sampling and the cusp on the arc side. -/
  js' : A.L
  jc' : A.L
  ζ' : A.K
  hζ' : IsPrimitiveRoot ζ' d
  /-- The time, error and common axes and the cusp variable among the variables of the arc
  block. -/
  ψa : wit.R.A ⊕ wit.R.B ↪ A.L
  ψSa : Unit ↪ A.L
  /-- The root orders of the time and error axes are those of the arc block, so the time root
  gives the coherent root `t₀` of `FiveData.receiver_at_roots`. -/
  order_eq : ∀ x, A.e (ψa (.inl x)) = wit.R.order x
  /-- The common row at `i` reads the common sheets of `wit.oa i`. -/
  rowC : ∀ i, (shape (wit.oa i).2).Reads js jc n d C.ι hζ
    (fun c => (tmpl (wit.oa i).2 (wit.oa i).1.1 c).common ((wit.oa i).1.2 _) ψb ψSb) (C.rows i)
  /-- The arc row at `k` reads the arc sheets of `wit.ob k`. -/
  rowA : ∀ k, (shape (wit.ob k).2).Reads js' jc' n d A.ι hζ'
    (fun c => (tmpl (wit.ob k).2 (wit.pair (wit.ob k).1.1) c).arc ((wit.ob k).1.2 _) ψa ψSa)
    (A.rows k)
  /-- The common point gates are stored for the point budget of the block. -/
  storedC : ∀ i c, Stored C.ι C.s
    (((tmpl (wit.oa i).2 (wit.oa i).1.1 c).common ((wit.oa i).1.2 _)
      ψb ψSb).gate js jc n d C.ι hζ)
  /-- The arc point gates are stored for the point budget of the block. -/
  storedA : ∀ k c, Stored A.ι A.s
    (((tmpl (wit.ob k).2 (wit.pair (wit.ob k).1.1) c).arc ((wit.ob k).1.2 _)
      ψa ψSa).gate js' jc' n d A.ι hζ')

namespace HLeaves

variable {m : ℕ} {wit : SuccessWitness p m} {C A : RowFamily m} {n d : ℕ} [NeZero n] [NeZero d]

/-- **Changing the rows without touching their leaves**: operations on the rows that keep every
row with explicit point gates of the same shape and leaves keep the tie. -/
def map (H : HLeaves wit C A n d) (f : RowData C.L C.K → RowData C.L C.K)
    (f' : RowData A.L A.K → RowData A.L A.K)
    (hf : ∀ (S : RowShape) (js jc : C.L) {ζ : C.K} (h : IsPrimitiveRoot ζ d) leaf r,
      S.Reads js jc n d C.ι h leaf r → S.Reads js jc n d C.ι h leaf (f r))
    (hf' : ∀ (S : RowShape) (js jc : A.L) {ζ : A.K} (h : IsPrimitiveRoot ζ d) leaf r,
      S.Reads js jc n d A.ι h leaf r → S.Reads js jc n d A.ι h leaf (f' r)) :
    HLeaves wit (C.map f) (A.map f') n d where
  shape := H.shape
  lev := H.lev
  tmpl := H.tmpl
  js := H.js
  jc := H.jc
  ζ := H.ζ
  hζ := H.hζ
  ψb := H.ψb
  ψSb := H.ψSb
  js' := H.js'
  jc' := H.jc'
  ζ' := H.ζ'
  hζ' := H.hζ'
  ψa := H.ψa
  ψSa := H.ψSa
  order_eq := H.order_eq
  rowC i := hf _ _ _ _ _ _ (H.rowC i)
  rowA k := hf' _ _ _ _ _ _ (H.rowA k)
  storedC := H.storedC
  storedA := H.storedA

attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

/-- **The tie survives compilation**: if the unstruck common and arc blocks read the sheets of a
witness, so do the compiled blocks in either order (`GateBlock.AtPrice.compile`, which reverses
the operands in the reverse order, rounds the shifts and fills and caps the stack). -/
def compile {κ : ℝ} {hk : 2 ≤ κ} {b j o R R' : ℕ} {M δ : ℝ} {E : Envelope} (p' : ℕ)
    [Fact p'.Prime] (hδ : 0 < δ) (x : GateBlock.AtPrice hk b j m o (M + δ / (units hk b j).R) E R)
    (y : GateBlock.AtPrice hk b j m o (M + δ / (units hk b j).R) E R') (dir : Bool)
    (H : HLeaves wit (RowFamily.ofBlock x.block) (RowFamily.ofBlock y.block) n d) :
    HLeaves wit (RowFamily.ofBlock (GateBlock.AtPrice.compile p' hδ x dir).gates)
      (RowFamily.ofBlock (GateBlock.AtPrice.compile p' hδ y dir).gates) n d :=
  H.map _ _ (fun _ _ _ _ _ _ _ hr => hr.compiled p' δ dir)
    (fun _ _ _ _ _ _ _ hr => hr.compiled p' δ dir)

end HLeaves

end LocalSplitting

end SectionConjecture.LogBound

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
local instance actualHSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

open LocalSplitting

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number in
/-- **The installed H entry keeps the tie**: its lead and internal rows are those of its gates
(`MarkedCatalogue.ArcGates.Installed`). -/
def hLeaves_installed {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
    {w₀ : Box f.π.A (2 * f.π.a) U₀} {P₀ : Packet r E D B W t i w₀.q} {v : RowLaws.Parameters}
    {R₀ : Roof qbar Set.univ} {n j h : ℕ} {M q A W₀ : ℝ} {env : Envelope}
    {gA : MarkedCatalogue.ArcGates w₀ P₀ v n j h M q A} (I : gA.Installed R₀ W₀ env)
    (ℓ : P₀.Label) {wit : SuccessWitness p h} {ns ds : ℕ} [NeZero ns] [NeZero ds]
    (H : HLeaves wit (RowFamily.ofMarked (gA.internal W₀ ℓ)) (RowFamily.ofMarked (gA.lead W₀ ℓ))
      ns ds) :
    HLeaves wit (RowFamily.ofMarked (I.entry.internal ℓ)) (RowFamily.ofMarked (I.entry.lead ℓ))
      ns ds := by
  rw [I.internal, I.lead]
  exact H

namespace OperandPairs

open Construction ProgramModes

variable {g P} {hi : g.threshold ≤ i} {z₀ : Regime}
  {V : Calendars r.window.toBand g.depth (r.round.k i) z₀}
  {T : ProgramTerms (2 * f.π.a) d g.Active}

/-- **Unstruck H operands that read the sheets give an arc entry that reads them**, in both orders
and at every strike: if the unstruck internal operand and the unstruck H lead of `OperandPairs`
read the sheets of a witness (`LocalSplitting.HLeaves`), so do the internal and lead rows of the
arc gates of the installed packet (`OperandPairs.packet`, `PacketBlocks.arc`). -/
def hLeaves_arc (b : g.OperandPairs P hi V T) {n j : ℕ}
    (hn : (g.packetCounts P hi V T).start j ≤ n) (ν : Request (2 * f.π.a) d) (y : g.Active)
    (x : (g.mesh P j).mesh.Q) (dir : Bool) (ℓ : P.Label) (W₀ : ℝ)
    {wit : SuccessWitness p ((g.packetCounts P hi V T).len n j ν y)} {ns ds : ℕ} [NeZero ns]
    [NeZero ds]
    (H : HLeaves wit (RowFamily.ofBlock (b.internal n j hn ν y ℓ).block)
      (RowFamily.ofBlock (b.main n j hn ν y .H ℓ).block) ns ds) :
    HLeaves wit (RowFamily.ofMarked ((b.packet.arc hn ⟨ν, .H, y, x, dir⟩ rfl).internal W₀ ℓ))
      (RowFamily.ofMarked ((b.packet.arc hn ⟨ν, .H, y, x, dir⟩ rfl).lead W₀ ℓ)) ns ds :=
  HLeaves.compile p (b.positive n j) _ _ dir H

end OperandPairs

namespace WindowPrograms

attribute [local instance] finite

variable {g P} (a : g.WindowPrograms P d Y)

open Volume

variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

open Flags RecoveredTables Prescribed.Strikes


variable {a}

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

/-- **The H programs at a success read the sheets of one witness** (trmean 190–268, trmark
193–220, Proof-BranchPrograms §5). One witness `wit` of the success, with `ns` samples and `ds`
cusp branches, such that at every strike and order, at the observed label `z.1.1.2.1` of the
success, the common internal rows and the arc lead rows of the H entry are the rows with explicit
point gates of the moving gates at the sheets of their positions (`LocalSplitting.HLeaves`). The
levels of `wit` are the actual H factors used by the labels, each once, so labels using one factor
share it and the prescribed count is kept.
Without this tie the statement is nearly empty: a `SuccessWitness` never mentions the sample, and
trivial lists would satisfy it. Only the point gates are identified here; the test, scores, sites
and evaluation of the compiled readings are matched separately. -/
structure ActualH (j n : ℕ) (hn : a.start j ≤ n) (ν : Request (2 * f.π.a) d) (y : a.alts j) {z}
    (_ : Success cloud (a.rows.series pool) j (n := n) z) where
  /-- The witness of the success, fixed before the strike and the order. -/
  wit : LocalSplitting.SuccessWitness p (a.len n j ν y)
  /-- The number of samples. -/
  ns : ℕ
  /-- The number of cusp branches. -/
  ds : ℕ
  [nz : NeZero ns]
  [dz : NeZero ds]
  /-- The rows of every strike and order at the observed label read the sheets of `wit`. -/
  leaves : ∀ (x : (g.mesh P j).mesh.Q) (dir : Bool),
    LocalSplitting.HLeaves wit
      (LocalSplitting.RowFamily.ofMarked
        ((a.five n j hn ⟨ν, .H, y, x, dir⟩ rfl).internal z.1.1.2.1))
      (LocalSplitting.RowFamily.ofMarked
        ((a.five n j hn ⟨ν, .H, y, x, dir⟩ rfl).lead z.1.1.2.1)) ns ds

variable (Live : ∀ j n, a.start j ≤ n → ∀ (_ : Request (2 * f.π.a) d) (_ : a.alts j) z,
    Success cloud (a.rows.series pool) j (n := n) z → Prop)
  (act : ∀ j n hn ν y z hz, Live j n hn ν y z hz → ActualH (a := a) j n hn ν y hz)

/-- **The receiver lists of the actual H programs**: at each live success, those of the witness
that the producer `act` gives there, for both orders and every strike at the observed label. The
producer fixes the relation of the witness to the draw (its roots, pairing of the lifts and
positions), so that the same witness serves `physicalOrder` and the actual base; no witness is
chosen here. The programs themselves are fixed for every label before the draw. -/
def actualLists : a.SuccessLists pool cloud :=
  successListsOf Live fun j n hn ν y z hz h => (act j n hn ν y z hz h).wit

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- One physical matching realizes the receiver lists of the actual H programs. -/
theorem realizes_actualLists :
    ∃ φ : a.Matching pool cloud, (actualLists Live act).Realizes φ :=
  realizes_successListsOf _ _

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
