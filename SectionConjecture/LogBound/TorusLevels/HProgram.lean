import SectionConjecture.LogBound.TorusLevels.ActualH
import SectionConjecture.LogBound.OperandSheets.Issued

/-!
# The H program: banks whose moving leaves are moving point gates

Doubt 4b in #3672, step 2 (P1); part of #2101 and #2130, on the way to `gate_lists` (#2098,
F9/G9 at H).

trmean 190–268, trchoice 351–360, Proof-PrescribedRows §§2–4, Proof-TemplateProducts §§4–6. The
H pair is issued from one family of banks (`OperandSheets.Banks`): the lead rows from the banks,
the internal rows from the same banks without the two last actions (`Banks.internal`), at the
price of `Banks.Fits` (`Banks.Fits.issue`, `Banks.Fits.price_rows`). At each window the point gate
of an address is the moving leaf of its letter times its preparation permutation
(`Placement.point`). The H program fixes, before any draw, every moving leaf as the point gate of
a moving point leaf (`FullRows.PointLeaf.moving`): the moving gate of the markings of the moving
sections in the chart frozen at the seed centre along a walk, with the Tate seed. Nothing here
depends on the draw.

* `MovingLeaf`: all the data of `PointLeaf.moving`; `MovingLeaf.leaf`, its point leaf.
* `HProgram`: banks with the moving leaves of every window given by moving point leaves.

Still to be supplied: the numerical requirements `Banks.Fits` of the program on the prescribed
grid (P2), the budget `Window.Paid` of its moving leaves (P4), and, at each success, the witness
whose sheets are these markings at the actual centres (P3).
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Pairing
open MarkedSystems HodgeBounds MarkedCharts MovingGates FourierGates TateSeeds SignedSamples
open OperandLetters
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

/-- **The H program** (doubt 4b step 2, P1; trmean 190–268): banks of the H instruction whose
moving leaf at every window and letter is the point gate of a moving point leaf, with the
sampling and cusp variables `js`, `jc` and the root of unity `ζ` of the Fourier conjugation. The
lead rows are issued from `A`, the internal rows from `A.internal`; both have these point gates.
Fixed before any draw. -/
structure HProgram (D : Design) (h o n d : ℕ) [NeZero n] [NeZero d] where
  /-- The banks. -/
  A : Banks D h o
  /-- The sampling variable. -/
  js : A.L
  /-- The cusp variable. -/
  jc : A.L
  /-- The root of unity of the Fourier conjugation. -/
  ζ : A.K
  hζ : IsPrimitiveRoot ζ d
  /-- The moving point leaf of every letter at every window. -/
  leaf : ∀ i, D.I → MovingLeaf n d A.L (A.B i).W.gen.portLayout.port
  /-- The moving leaves are their point gates. -/
  motion_eq : ∀ i c, (A.row i).placement.motion c = (leaf i c).leaf.point js jc n d A.ι hζ

end OperandSheets

end SectionConjecture.LogBound
