import SectionConjecture.LogBound.LocalSplitting.FixedRoots

/-!
# The H programs read the marked-fibre cover over the sample

Doubt 4b in #3672; part of #2101 and #2130, on the way to `gate_lists` (#2098, F9/G9 at H).

trmean 190–268, trmark 193–220, Proof-BranchPrograms §5, Proof-InternalSpecialization §1. At a
success, the rows of the H programs are the rows with explicit point gates
(`FullRows.RowData.ofLeaves`) whose point gate at each letter is the moving point gate of a walk
through one level (`FullRows.PointLeaf.moving`), read at the sheets of the position. The position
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
* `WindowPrograms.ActualH`: one witness tying the H programs of every strike, order and label at a
  success; `WindowPrograms.actualLists`, the receiver lists of `successListsOf` for a producer of
  `ActualH` at the live successes.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Pairing
open MarkedSystems HodgeBounds MarkedCharts MovingGates FourierGates TateSeeds SignedSamples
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

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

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

/-- **The H rows read the sheets of a witness.** For a common internal block `C` and an arc lead
block `A` of `m` marked rows: the shape and, at each letter, the level and the template of its point
gate, by window (and common lift); on each side the variables `js`, `jc`, the root of unity and one
renaming of the axes and the cusp variable. The common row at `i` is the row with explicit point
gates of the common leaves at the sheets of `wit.oa i`; the arc row at `k` is that of the arc leaves
at the sheets of `wit.ob k`, with the template of the paired common lift. Both are stored for the
point budgets of their blocks. Then `LevelWitness.walk_frozen` gives the hypothesis `hV` of
`FullRows.compiled_minus_eq_marked` at `physicalOrder`, through `SuccessWitness.forward_eq`. -/
structure HLeaves {κ : ℝ} {hk : 2 ≤ κ} {b j m o : ℕ} {q : ℝ} (wit : SuccessWitness p m)
    (C A : MarkedRows hk b j m q o) (n d : ℕ) [NeZero n] [NeZero d] where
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
  rowC : ∀ i, ∃ (u v : Term (Atom (shape (wit.oa i).2).I (shape (wit.oa i).2).J))
    (L₁ L₂ : (Block (shape (wit.oa i).2).M C.L C.K)ˣ)
    (present future : Set (shape (wit.oa i).2).M.port) (Y : Finset ℝ) (hY : Y.Nonempty)
    (C₁ C₂ : ℝ),
    C.rows i = RowData.ofLeaves js jc n d C.ι hζ (shape (wit.oa i).2).M (shape (wit.oa i).2).I
      (shape (wit.oa i).2).J u v
      (fun c => (tmpl (wit.oa i).2 (wit.oa i).1.1 c).common ((wit.oa i).1.2 _)
        ψb ψSb)
      (shape (wit.oa i).2).τ L₁ L₂ present future Y hY C₁ C₂
  /-- The arc row at `k` reads the arc sheets of `wit.ob k`. -/
  rowA : ∀ k, ∃ (u v : Term (Atom (shape (wit.ob k).2).I (shape (wit.ob k).2).J))
    (L₁ L₂ : (Block (shape (wit.ob k).2).M A.L A.K)ˣ)
    (present future : Set (shape (wit.ob k).2).M.port) (Y : Finset ℝ) (hY : Y.Nonempty)
    (C₁ C₂ : ℝ),
    A.rows k = RowData.ofLeaves js' jc' n d A.ι hζ' (shape (wit.ob k).2).M (shape (wit.ob k).2).I
      (shape (wit.ob k).2).J u v
      (fun c => (tmpl (wit.ob k).2 (wit.pair (wit.ob k).1.1) c).arc ((wit.ob k).1.2 _)
        ψa ψSa)
      (shape (wit.ob k).2).τ L₁ L₂ present future Y hY C₁ C₂
  /-- The common point gates are stored for the point budget of the block. -/
  storedC : ∀ i c, Stored C.ι C.s
    (((tmpl (wit.oa i).2 (wit.oa i).1.1 c).common ((wit.oa i).1.2 _)
      ψb ψSb).gate js jc n d C.ι hζ)
  /-- The arc point gates are stored for the point budget of the block. -/
  storedA : ∀ k c, Stored A.ι A.s
    (((tmpl (wit.ob k).2 (wit.pair (wit.ob k).1.1) c).arc ((wit.ob k).1.2 _)
      ψa ψSa).gate js' jc' n d A.ι hζ')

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
cusp branches, such that at every strike, order and label the common internal rows and the arc
lead rows of the H entry are the rows with explicit point gates of the moving gates at the sheets
of their positions (`LocalSplitting.HLeaves`). The levels of `wit` are the actual H factors used
by the labels, each once, so labels using one factor share it and the prescribed count is kept.
Without this tie the statement is nearly empty: a `SuccessWitness` never mentions the sample, and
trivial lists would satisfy it. Only the point gates are identified here; the test, scores, sites
and evaluation of the compiled readings are matched separately. -/
structure ActualH (j n : ℕ) (hn : a.start j ≤ n) (ν : Request (2 * f.π.a) d) (y : a.alts j) {z}
    (_ : Success cloud (a.rows.series pool) j (n := n) z) where
  /-- The witness of the success, fixed before the strike, the order and the label. -/
  wit : LocalSplitting.SuccessWitness p (a.len n j ν y)
  /-- The number of samples. -/
  ns : ℕ
  /-- The number of cusp branches. -/
  ds : ℕ
  [nz : NeZero ns]
  [dz : NeZero ds]
  /-- The rows of every strike, order and label read the sheets of `wit`. -/
  leaves : ∀ (x : (g.mesh P j).mesh.Q) (dir : Bool) (ℓ : P.Label),
    LocalSplitting.HLeaves wit ((a.five n j hn ⟨ν, .H, y, x, dir⟩ rfl).internal ℓ)
      ((a.five n j hn ⟨ν, .H, y, x, dir⟩ rfl).lead ℓ) ns ds

variable (Live : ∀ j n, a.start j ≤ n → ∀ (_ : Request (2 * f.π.a) d) (_ : a.alts j) z,
    Success cloud (a.rows.series pool) j (n := n) z → Prop)
  (act : ∀ j n hn ν y z hz, Live j n hn ν y z hz → ActualH (a := a) j n hn ν y hz)

/-- **The receiver lists of the actual H programs**: at each live success, those of the witness
that the producer `act` gives there, for both orders, every strike and every label. The producer
fixes the relation of the witness to the draw (its roots, pairing of the lifts and positions), so
that the same witness serves `physicalOrder`, the actual base and the receiver `hV`; no witness
is chosen here. -/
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
