import SectionConjecture.LogBound.RankTests.Ordinary

/-!
# Parametrizing subgroups of the paired register

Lemma 17.1. Use the same integral parametrization of a test
before and after passing to the internal band.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankTests

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open DigitWindows ScalarCopy Register Ranks

open Labels
open Shear (twice)
variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable {f : ∀ j, B j →+ A j} {I J D : FI} {p : Labels f I J}

/-- A presentation of a test by columns on its own band.
The ordinary integer matrix is allowed to depend on the stage. -/
structure Chart {A : ℕ → Type} [∀ j, AddCommGroup (A j)]
    {T : Type} {r : ℕ → Region}
    (p : ∀ j, A j ≃+ Columns T (r j)) (D : FI) (X : Restrictions A) where
  g : ∀ j, Columns D.α (r j) ≃+ X j
  F : ℕ → Matrix T D.α ℤ
  coordinates : ∀ j x, p j (g j x).val = mv (F j) x

namespace Chart

variable {T : Type} {X : Restrictions A}
variable {r : ℕ → Region} {t : ∀ j, A j ≃+ Columns T (r j)}
variable (e : Chart t D X)

variable [∀ j, Alphabet (A j)]

/-- The ordinary parametrization applied to both copies. -/
@[implicit_reducible] def param [M : World] (i : ★ ℕ) :
    Hom (Band.wire (☆(r i)) (columns D)) (sub (paired X) i) :=
  ☆((basis (e.g i)).toAddMonoidHom)

/-- The parameter change on the subgroup is bijective. -/
theorem bij : ∀ᵂ M, ∀ i : ★ ℕ, (e.param i).Bij := by
  eventually M =>
  intro i
  constructor
  · intro x y h
    unfold param Band.wire columns sub paired at *
    transfer +merge [h]
    exact (basis (e.g i)).injective h
  · intro x
    unfold param Band.wire columns sub paired at *
    transfer +merge
    exact (basis (e.g i)).surjective x

end Chart

end
end SectionConjecture.LogBound.RankTests
