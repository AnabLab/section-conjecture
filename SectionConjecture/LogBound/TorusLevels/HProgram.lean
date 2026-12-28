import SectionConjecture.LogBound.TorusLevels.ActualH
import SectionConjecture.LogBound.OperandSheets.Issued

/-!
# The H program: two fixed expansions whose moving leaves are moving point gates

Doubt 4b in #3672, step 2 (P1); part of #2101 and #2130, on the way to `gate_lists` (#2098,
F9/G9 at H).

trmean 190–205 and 256–274, trchoice 351–360 and 407–425, Proof-InternalSpecialization §1. The
H pair is issued from two banks (`OperandSheets.Banks`) on the same design and length: the lead
rows from a bank around the issued arc centre with its two last actions, the internal rows from a
second bank around the issued common centre with both last actions the identity. Both banks share
the scored banks of the windows, the scalar preparations and the fills (`HFrame`); the moving
point series, the variables, depths and budgets, and the enumeration are those of each expansion
(`HExpansion`). At each window the point gate of an address is the moving leaf of its letter times
its preparation permutation (`Placement.point`); here every moving leaf is the point gate of a
moving point leaf (`FullRows.PointLeaf.moving`): the moving gate of the markings of the moving
sections around the centre of the expansion along a walk, with the Tate seed. Nothing here
depends on the draw. The general `Placements.Priced.pairs` reads the internal rows from the lead
bank (`OperandCosts.Inside.banks`) and does not cover this program.

* `MovingLeaf`: all the data of `PointLeaf.moving`; `MovingLeaf.leaf`, its point leaf.
* `HFrame`, `HExpansion`, `HExpansion.banks`: the shared frame, one expansion and its bank.
* `HFrame.shape`, `HExpansion.reads_sheet`, `HExpansion.reads_issue`: the rows of the bank, and
  the issued rows, read its moving point leaves on the shape of the window with the shared
  preparations (`LocalSplitting.RowShape.Reads`, the form of `LocalSplitting.HLeaves`).
* `HProgram`: the frame with the arc and the common expansion; `HProgram.lead`,
  `HProgram.internal`, the two banks; `HProgram.internal_fits`: the internal bank fits once its
  own depths, pit and moving leaves are paid.

Still to be supplied: the numerical requirements `Banks.Fits` of the lead bank and the three
conditions of `internal_fits` on the prescribed grid, and the assembly of `OperandPairs` at H from
them (P2), the budget `Window.Paid` of the moving leaves (P4), and, at each success, the witness
whose sheets are these markings at the actual centres (P3).
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Pairing
open MarkedSystems HodgeBounds MarkedCharts MovingGates FourierGates TateSeeds SignedSamples
open OperandLetters Schanuel.ThermalPrice PlacementMean InternalSheets PriceRows CostedLists
open MarkedCatalogue
open scoped Classical

namespace OperandSheets

/-- **All the data of one moving point leaf** (`FullRows.PointLeaf.moving`), on the ports `P` of
the modem, in the variables `L` of the block: the bottom and marked chart, the variables `J` of
the markings and `J'` of the substitution `s`, the labels with the action, modes, jets and shears,
the markings `γ` at the `k + 1` vertices of a walk, the coordinates, the seed route with its
labels, action, modes, jets and markings, the renamings into `L`, the spectator registers, the hub
ports and the template permutation. -/
structure MovingLeaf (n d : ℕ) (L P : Type) where
  /-- The bottom data. -/
  S : Bottom
  /-- The marked chart. -/
  M : MarkedChart S
  /-- The variables of the markings. -/
  J : Type
  [fJ : Fintype J]
  [dJ : DecidableEq J]
  /-- The variables of the substitution. -/
  J' : Type
  [fJ' : Fintype J']
  [dJ' : DecidableEq J']
  /-- The substitution. -/
  s : Subst J J' qbar
  /-- The labels of the moving gate. -/
  Lm : Type
  [fLm : Fintype Lm]
  [dLm : DecidableEq Lm]
  /-- The action on the labels. -/
  ρ : M.G → Equiv.Perm Lm
  /-- The modes. -/
  D : ℕ
  /-- The length of the intermediate jets. -/
  m : ℕ
  /-- The number of steps of the walk. -/
  k : ℕ
  /-- The label permutations. -/
  shear : Fin (k + 1) → Equiv.Perm Lm
  /-- The markings along the walk. -/
  γ : Fin (k + 1) → (M.F.A →+* Puiseux J qbar)
  hγ : ∀ i y, γ i y ∈ s.Rooted
  /-- The chart coordinates. -/
  U : Coords S
  /-- The labels of the seed gate. -/
  LS : Type
  [fLS : Fintype LS]
  [dLS : DecidableEq LS]
  /-- The action on the seed labels. -/
  ρS : M.G → Equiv.Perm LS
  /-- The modes of the seed. -/
  DS : ℕ
  /-- The length of the seed jets. -/
  mS : ℕ
  /-- The seed route. -/
  r : Route S LS
  /-- The seed markings. -/
  γS : r.Markings M U
  hγS : ∀ i y, (γS i).1 y ∈ (fibre U).Rooted
  /-- The variables of the substitution among the variables of the block. -/
  ψM : J' ↪ L
  /-- The cusp variable among the variables of the block. -/
  ψS : Unit ↪ L
  /-- The spectator registers. -/
  Sp : Type
  [fSp : Fintype Sp]
  [dSp : DecidableEq Sp]
  /-- The hub ports. -/
  eM : Pump.Hub n d ((Lm × Bool × Fin D) × (LS × Bool × Fin DS)) × Sp ≃ P
  /-- The template permutation. -/
  τ : Equiv.Perm P

namespace MovingLeaf

attribute [instance] MovingLeaf.fJ MovingLeaf.dJ MovingLeaf.fJ' MovingLeaf.dJ' MovingLeaf.fLm
  MovingLeaf.dLm MovingLeaf.fLS MovingLeaf.dLS MovingLeaf.fSp MovingLeaf.dSp

variable {n d : ℕ} {L P : Type} (x : MovingLeaf n d L P)

/-- The moving point leaf of the data. -/
def leaf : PointLeaf n d L P :=
  PointLeaf.moving n d x.s x.ρ x.D x.m x.shear x.γ x.hγ x.U x.ρS x.DS x.mS x.r x.γS x.hγS x.ψM
    x.ψS x.eM x.τ

end MovingLeaf

variable {D : Design} {h o : ℕ}

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

/-- **The frame shared by both expansions** of the H program (trmean 190–205, trchoice
407–425): the scored bank of every window, the scalar preparations of all placed copies and the
fills. The design and the length are those of the H instruction. -/
structure HFrame (D : Design) (h : ℕ) where
  /-- The ports of each window. -/
  X : Fin h → Type
  [ports : ∀ i, Fintype (X i)]
  /-- The scored bank of each window. -/
  B : ∀ i, Scored.Bank (X i)
  /-- The scalar preparations of all placed copies. -/
  prep : ∀ i, D.I ⊕ D.J → Slot D.q × List Bool → Equiv.Perm (B i).W.gen.portLayout.port
  /-- The present legs. -/
  present : ∀ i, Set (B i).Leg
  /-- The future legs. -/
  future : ∀ i, Set (B i).Leg
  disjoint : ∀ i, Disjoint (present i) (future i)

attribute [instance] HFrame.ports

/-- **One algebraic expansion of the H program** around a fixed centre: the variables with their
root orders, the field with its embedding, the ordinary depths and budget, the slots, winds and
shifts, the sampling and cusp variables `js`, `jc`, the root of unity `ζ` of the Fourier
conjugation, and the moving point leaf of every letter at every window. -/
structure HExpansion (F : HFrame D h) (o n d : ℕ) where
  /-- The variables. -/
  L : Type
  [finite : Fintype L]
  /-- The coefficient field. -/
  K : Type
  [field : Field K]
  [number : NumberField K]
  /-- The root orders. -/
  e : L → ℕ+
  /-- The embedding of the coefficients. -/
  ι : K →+* qbar
  /-- The ordinary depths. -/
  S : L → ℝ
  /-- The budget. -/
  s : GrowthBudget K e
  /-- The slots. -/
  slot : L ↪ Fin o
  /-- The winds. -/
  wind : L → ℕ+
  /-- The shifts. -/
  shift : L → Circle
  /-- The sampling variable. -/
  js : L
  /-- The cusp variable. -/
  jc : L
  /-- The root of unity of the Fourier conjugation. -/
  ζ : K
  hζ : IsPrimitiveRoot ζ d
  /-- The moving point leaf of every letter at every window. -/
  leaf : ∀ i, D.I → MovingLeaf n d L (F.B i).W.gen.portLayout.port

/-- The shape of the rows at the window `i`: the addresses of the design, with the shared
preparations of the references and of the letters. -/
def HFrame.shape (F : HFrame D h) (i : Fin h) : LocalSplitting.RowShape where
  M := (F.B i).W.gen.portLayout
  I := Address D.I D.q
  J := Address D.J D.q
  τ a := F.prep i (.inr a.1) a.2
  π a := F.prep i (.inl a.1) a.2

namespace HExpansion

attribute [instance] HExpansion.finite HExpansion.field HExpansion.number

variable {F : HFrame D h} {o n d : ℕ} [NeZero n] [NeZero d] (x : HExpansion F o n d)

/-- The bank of the expansion with the given last gates: at every window the moving leaf of a
letter is the point gate of its moving point leaf, prepared by the shared preparation. -/
def banks (last : ∀ i, Bool → (Block (F.B i).W.gen.portLayout x.L x.K)ˣ) : Banks D h o where
  L := x.L
  K := x.K
  e := x.e
  ι := x.ι
  S := x.S
  s := x.s
  slot := x.slot
  wind := x.wind
  shift := x.shift
  X := F.X
  B := F.B
  row i :=
    { placement :=
        { motion := fun c => (x.leaf i c).leaf.point x.js x.jc n d x.ι x.hζ
          prep := F.prep i }
      last := last i
      present := F.present i
      future := F.future i
      disjoint := F.disjoint i }

theorem banks_motion (last : ∀ i, Bool → (Block (F.B i).W.gen.portLayout x.L x.K)ˣ) (i : Fin h)
    (c : D.I) :
    ((x.banks last).row i).placement.motion c = (x.leaf i c).leaf.point x.js x.jc n d x.ι x.hζ :=
  rfl

/-- **The rows of the bank read its moving point leaves**, on the shape of the window with the
shared preparations, at every signal and in both orders (`LocalSplitting.RowShape.Reads`). -/
theorem reads_sheet (last : ∀ i, Bool → (Block (F.B i).W.gen.portLayout x.L x.K)ˣ) (i : Fin h)
    (R : ℝ) (dir : Bool) :
    (F.shape i).Reads x.js x.jc n d x.ι x.hζ (fun a => (x.leaf i a.1).leaf)
      (((x.banks last).row i).sheet R dir).data :=
  ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

variable {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k} {d₀ d' : ℕ} {Y : Type}

/-- **The issued rows read the moving point leaves** (`Banks.Fits.issue`). -/
theorem reads_issue (last : ∀ i, Bool → (Block (F.B i).W.gen.portLayout x.L x.K)ˣ)
    (a : (x.banks last).Fits hk b j M E) (T : ProgramTerms d₀ d' Y) (ν : Request d₀ d') (y : Y)
    (t : LogBound.Test)
    (he : T.pair b j ν y t =
      ⟨D.α, D.pair.term (signal k j) false, D.pair.term (signal k j) true⟩) (i : Fin h) :
    (F.shape i).Reads x.js x.jc n d x.ι x.hζ (fun a => (x.leaf i a.1).leaf)
      ((a.issue T ν y t he).block.rows i) :=
  x.reads_sheet last i _ false

end HExpansion

/-- **The H program** (doubt 4b step 2, P1; trmean 190–205, trchoice 407–425): two algebraic
expansions fixed before any draw, one around the issued arc centre and one around the issued
common centre, on one shared frame (scored banks, scalar preparations, fills) of the H design.
The lead rows are issued from the arc expansion with its last gates (`HProgram.lead`), the
internal rows from the common expansion without last gates (`HProgram.internal`). The moving
point series, the variables and the enumeration of the two expansions are independent; they are
compared only after evaluation, through the witness of a success (`LocalSplitting.HLeaves`). -/
structure HProgram (D : Design) (h o n d : ℕ) where
  /-- The shared frame. -/
  F : HFrame D h
  /-- The expansion around the arc centre. -/
  arc : HExpansion F o n d
  /-- The two last gates of the lead rows. -/
  last : ∀ i, Bool → (Block (F.B i).W.gen.portLayout arc.L arc.K)ˣ
  /-- The expansion around the common centre. -/
  common : HExpansion F o n d

namespace HProgram

variable {n d : ℕ} [NeZero n] [NeZero d] (Pr : HProgram D h o n d)

/-- The bank of the lead rows. -/
def lead : Banks D h o := Pr.arc.banks Pr.last

/-- The bank of the internal rows: the common expansion, both last gates the identity. -/
def internal : Banks D h o := Pr.common.banks fun _ _ => 1

variable {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k}

/-- **The internal bank fits once its own depths, pit and moving leaves are paid**: the size,
heat, letters and margin are those of the lead bank, since both share the frame and the design. -/
theorem internal_fits (a : Pr.lead.Fits hk b j M E) (depth : ∀ l, 0 < Pr.common.S l)
    (pit : tick b * (5 * Pr.common.s.pit Pr.common.S) ≤ signal k j * E.F)
    (motion : ∀ i c, Pr.common.s.Carries
      ((Pr.common.leaf i c).leaf.point Pr.common.js Pr.common.jc n d Pr.common.ι
        Pr.common.hζ)) :
    Pr.internal.Fits hk b j M E where
  pos := a.pos
  depth := depth
  pit := pit
  letters := a.letters
  margin := a.margin
  heat := a.heat
  size := a.size
  paid i := ⟨motion i, fun _ => Pr.common.s.carries_one⟩

end HProgram

end OperandSheets

end SectionConjecture.LogBound
