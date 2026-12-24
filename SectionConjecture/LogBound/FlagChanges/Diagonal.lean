import SectionConjecture.LogBound.FlagChanges.Unpack
import SectionConjecture.LogBound.MarkedWires.Diagonal

/-!
# One transition on both coefficient copies

Lemma 20.2 (`lem:nominated`). Compare Addendum Proposition `prop:L202` and the equality of D_M and D_S in Section 16.
-/

namespace SectionConjecture.LogBound.FlagChanges

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires

variable {K : Region} {Z : Systems} {a b : Ingress Z K h d}

/-- Combine the changes on the moving block and its duplicate
without remaking the list of columns. -/
def joined {A B : Type} (g : AddAut (Columns A K)) (t : AddAut (Columns B K)) :
    AddAut (Columns (A ⊕ B) K) :=
  (Shape.combine K A B).symm.trans ((g.prodCongr t).trans (Shape.combine K A B))

variable {g : AddAut (Columns Z.moving.α K)} {t : AddAut (Columns Z.duplicate.α K)}
  (hg : Carries g a.allowed b.allowed)
  (ht : ∀ x, t (a.coeff x) = b.coeff (hg.restrict x))

include ht

/-- The affine change on the raw lists carries the graph embedding
of a moving input to the graph embedding after changing input. -/
theorem diagonal (x : a.allowed) :
    joined g t (a.diagonal x) = b.diagonal (hg.restrict x) := by
  let e := Shape.combine K Z.moving.α Z.duplicate.α
  change e ((g.prodCongr t) (e.symm (e (x.val, a.coeff x)))) =
    e (g x.val, b.coeff (hg.restrict x))
  rw [e.symm_apply_apply]
  exact congrArg e (Prod.ext rfl (ht x))

/-- The two diagonal conditions correspond in both directions. -/
theorem matched : Carries (joined g t) a.central.raw b.central.raw := by
  change Carries (joined g t) a.diagonal.range b.diagonal.range
  rw [AddMonoidHom.range_eq_map, AddMonoidHom.range_eq_map]
  exact (Carries.top hg.restrict).image a.diagonal b.diagonal (diagonal hg ht)

/-- The induced map on the graph is the one coming from the
moving input. No splitting of the kernel is involved. -/
theorem on_graph (x : a.allowed) :
    (matched hg ht).restrict (a.graph x) = b.graph (hg.restrict x) :=
  Subtype.ext (diagonal hg ht x)

end
end SectionConjecture.LogBound.FlagChanges
