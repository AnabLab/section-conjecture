import SectionConjecture.LogBound.RankTests.Matrix
import SectionConjecture.LogBound.ScalarCopy.Full

/-!
# Exact length of each ordinary subgroup test

Lemma 17.1. Express the original register measurement as the
pullback by the integral matrix of the test. The equality holds
before standard parts, averages or ultrafilter limits.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankTests

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open ScalarCopy Register Ranks

open Labels
open Shear (twice)
variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable {f : ∀ j, B j →+ A j} {I J D : FI} {p : Labels f I J}

open PadCalculus Availability Active

namespace Chart
variable {X : Restrictions A} {Y : Restrictions B}
variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]
variable [M : World] [Arith M] [BandRules M]

/-- Matrix on the ambient list including the scalar columns. -/
def fullMap (e : Chart p.left D X) (i : ★ ℕ) :
    Matrix ((columns I).E ⊕ (columns J).E) (columns D).E (★ ℤ) :=
  asMat ℤ _ _ (e.primary i)

/-- Matrix on the scalar list. -/
def scalarMap (e : Chart p.right D Y) (i : ★ ℕ) :
    Matrix (columns J).E (columns D).E (★ ℤ) :=
  asMat ℤ _ _ (e.scalar i)

variable [Finite (columns I).E] [Finite (columns J).E] [Finite (columns D).E]
variable {u : ℕ → ℕ} {i : ★ ℕ} {c : ℕ} (l : p.Full u i c)

/-- The first marginal evaluated on the actual tested subgroup. -/
theorem full_eq (e : Chart p.left D X) (he : (e.param i).Bij)
    (h : (p.first i).comp ((Register.inc (paired X) i).comp (e.param i)) =
      (p.band i).mapZ (e.primary i)) :
    amount l.point.X (paired X) = size (pull ((p.band i).zMap (e.fullMap i))
      ((measure l.m l.generic).run (p.band i) l.Y)) := by
  unfold amount
  rw [← Shear.size_reparam he, ← pull_comp, fullMap, Band.ExternalKit.zMap_asMat, ← h,
    pull_comp (p.first i)]
  rfl

/-- The second marginal evaluated using the copied grid. -/
theorem scalar_eq (e : Chart p.right D Y) (he : (e.param i).Bij)
    (h : (p.second i).comp ((Register.inc (paired Y) i).comp (e.param i)) =
      (p.band i).mapZ (e.scalar i)) :
    amount l.point.Y (paired Y) = size (pull ((p.band i).zMap (e.scalarMap i))
      ((measure l.m l.generic).run (p.band i) l.X)) := by
  unfold amount
  rw [← Shear.size_reparam he, ← pull_comp, scalarMap, Band.ExternalKit.zMap_asMat, ← h,
    pull_comp (p.second i)]
  rfl

end Chart

end
end SectionConjecture.LogBound.RankTests
