import SectionConjecture.LogBound.FlagChanges.Simultaneous
import SectionConjecture.LogBound.TorusActions.Copies

/-!
# Nominated coordinates on the unreduced wires

Lemma 20.2 (`lem:nominated`), Addendum Proposition `prop:L202`.
A choice on the raw register and separate choices on the path and
torus quotients. Only the generator of the twist is shared.
-/

namespace SectionConjecture.LogBound.NominatedFrames

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A L : Type} [AddCommGroup A] [Field L]
    {Y : A} {y : S.Q → Lˣ}

/-- A frame of the raw module, a division point with a cycle basis,
and the markings of all scalar coordinates at the same evaluation. -/
structure Chart (Z : Systems) (K : Region) (h : ℕ) (S : Polylogarithm.Shape)
    (Y : A) (y : S.Q → Lˣ) where
  moving : AddAut (Columns Z.moving.α K)
  path : PathCoordinates.Mark h (2 ^ K.len) Y
  torus : TorusActions.Endpoint (2 ^ K.len) y

namespace Chart

variable (a b c : Chart Z K h S Y y)

/-- From coordinates in one unreduced frame to coordinates in another. -/
def raw : AddAut (Columns Z.moving.α K) := a.moving.symm.trans b.moving

/-- Internal choices on the raw module cancel before any restriction. -/
theorem across (x : Columns Z.moving.α K) : b.raw c (a.raw b x) = a.raw c x := by
  simp only [raw, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]

/-- The same ratio of generators on the moving and scalar polynomials. -/
def frame : ShortTranslations.Frame h K.len :=
  a.path.frame b.path (a.torus.ratio b.torus) S.D

/-- The polynomial change is independent of the intermediate raw frame,
path marking and torus data. -/
theorem through (x : Ranks.Block h d K.len) :
    (b.frame c).act d ((a.frame b).act d x) = (a.frame c).act d x := by
  rw [frame, frame, frame, PathCoordinates.Mark.through, ← TorusActions.Endpoint.through]

end Chart

end
end SectionConjecture.LogBound.NominatedFrames
