import SectionConjecture.LogBound.EndpointFlags.Paths

/-!
# From paired long markings to the paths of a receiver

For Lemma `lem:nominated` (`trmark.tex`, lines 338–419), use the same long markings at every
digit level. Cut the paired division points to the actual band and use the arc division
point also for the reference chart. Only the basis of this chart needs to be supplied.
-/

namespace SectionConjecture.LogBound.EndpointFlags.Paths

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Flags DigitBlocks ScalarCopy Ranks Realization MarkedWires ShortTranslations
open FlagChanges PolyAction PolynomialFrames RegisterMatch JointFlags NominatedFrames
open OAI.NumberTheory.Transcendence.PadicSchanuel
open TerminalFrames LocalWeights
open scoped Classical

attribute [local instance] group TorusCovariance.Run.fin TorusCovariance.Run.dec

variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
  {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
  {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

/-- Choices of frames at the receiver. The common basis belongs to the given long mark.
The two endpoint torus markings already belong to the shared scalar calculation. -/
structure Frames (q : Shared b K C i) (h : ℕ) (A : Type) [AddCommGroup A] (l : ℕ) where
  common : AddAut (Columns Z.moving.α K)
  arc : AddAut (Columns Z.moving.α K)
  reference : AddAut (Columns Z.moving.α K)
  arcBasis : Marking.Basis h (2 ^ l) A
  referenceBasis : Marking.Basis h (2 ^ K.len) A
  torus : TorusActions.Endpoint (2 ^ K.len) q.final.start

variable {h d m j : ℕ} {A : Type} [AddCommGroup A] {Y : A}

/-- Realize a paired reading in the prescribed frames. At a digit level only the width of
that level has to fit the short translation. The total capacity suffices by `Even.upper`. -/
def ofPaired (q : Shared b K C i) (R : Ingress Z K h d)
    (x : PathCoordinates.Mark h (2 ^ (j + m)) Y) (T : A) (ν : Request h d)
    (hp : PathReadings.Paired m j x T ν) (s : ℕ)
    (hl : K.len ≤ j + m) (hb : K.len ≤ (s + 1) * m)
    (F : Frames q h A (j + m)) : Paths q h d :=
  let e : 2 ^ (j + m) = 2 ^ (j + m - K.len) * 2 ^ K.len := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  let f : PathCoordinates.Mark h (2 ^ (j + m)) Y := ⟨T, by
    obtain ⟨z, rfl, -⟩ := hp F.arcBasis
    exact z.projects, F.arcBasis⟩
  let z := PathLifts.cut f e (by positivity) (by positivity)
  { points := A
    target := Y
    R := R
    r := ⟨F.reference, ⟨z.root, z.projects, F.referenceBasis⟩, F.torus⟩
    a := ⟨F.common, PathLifts.cut x e (by positivity) (by positivity), q.common⟩
    c := ⟨F.arc, z, q.final.reference.left⟩
    m := m
    j := j
    W := 2 ^ (j + m - K.len)
    s := s
    ν := ν
    x := x
    f := f
    T := T
    pair := hp
    split := rfl
    cut := e
    positive := by positivity
    left := rfl
    right := rfl
    length := fun u _ => Even.upper hb u
    start := rfl
    stop := rfl }

variable (q : Shared b K C i) (R : Ingress Z K h d)
  (x : PathCoordinates.Mark h (2 ^ (j + m)) Y) (T : A) (ν : Request h d)
  (hp : PathReadings.Paired m j x T ν) (s : ℕ)
  (hl : K.len ≤ j + m) (hb : K.len ≤ (s + 1) * m)
  (F : Frames q h A (j + m))

/-- The three conditions used for the split in `MarkedWindows.LeafRows`. -/
theorem ofPaired_split :
    let a := ofPaired q R x T ν hp s hl hb F
    a.R = R ∧ a.s = s ∧ a.c.path.root = a.r.path.root :=
  ⟨rfl, rfl, rfl⟩

/-- The two projected roots of the nominated paths. -/
theorem ofPaired_roots :
    let a := ofPaired q R x T ν hp s hl hb F
    a.a.path.root = (2 ^ (j + m - K.len) : ℕ) • x.root ∧
      a.c.path.root = (2 ^ (j + m - K.len) : ℕ) • T :=
  ⟨rfl, rfl⟩

/-- The input permutation depends only on the common and arc moving frames. -/
theorem ofPaired_input :
    (ofPaired q R x T ν hp s hl hb F).input =
      q.indices.move (F.common.symm.trans F.arc) :=
  rfl

end
end SectionConjecture.LogBound.EndpointFlags.Paths
