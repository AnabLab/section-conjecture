import SectionConjecture.LogBound.NominatedFrames.View

/-!
# The common change of the two raw coefficient systems

Section 21.7 and Addendum Proposition `prop:L202`. Both equations
are conclusions of cancellation on the original presentation.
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

variable {I : Type} (E : Z.duplicate.α ≃ I × S.Pin) (R : Ingress Z K h d)
  (r a b : Chart Z K h S Y y)

/-- The moving change induces exactly the scalar matrix on the second
coefficient list, even if neither endpoint used the original torus marking. -/
theorem coefficient (x : allowed R r a) :
    TorusActions.copies S E a.torus b.torus ((view E R r a).coeff x) =
      (view E R r b).coeff ((carries R r a b).restrict x) := by
  change TorusActions.copies S E a.torus b.torus
    (TorusActions.copies S E r.torus a.torus (R.coeff (pull R r a x))) =
    TorusActions.copies S E r.torus b.torus
      (R.coeff (pull R r b ((carries R r a b).restrict x)))
  rw [underlying, TorusActions.factor]

/-- The moving polynomial on corresponding inputs is obtained by
the path substitution determined by the two endpoints. -/
theorem polynomial (x : allowed R r a) :
    (view E R r b).poly ((carries R r a b).restrict x) =
      (a.frame b).act d ((view E R r a).poly x) := by
  change (r.frame b).act d (R.poly (pull R r b ((carries R r a b).restrict x))) =
    (a.frame b).act d ((r.frame a).act d (R.poly (pull R r a x)))
  rw [underlying, Chart.through]

/-- The common diagram induces a transition before any test or
short digit has been specified. -/
def transition (u : Others Z.shape K) : Transition (view E R r a) (view E R r b) where
  moving := a.raw b
  torus := TorusActions.copies S E a.torus b.torus
  others := u
  frame := a.frame b
  carries := carries R r a b
  coeff := coefficient E R r a b
  poly := polynomial E R r a b

end
end SectionConjecture.LogBound.NominatedFrames
