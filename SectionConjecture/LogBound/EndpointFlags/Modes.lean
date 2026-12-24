import SectionConjecture.LogBound.FinalReturns.Preserve
import SectionConjecture.LogBound.RegisterMatch.Junction

/-!
# Complete labels along the shared steps

Lemma 21.5 (`lem:fixD`) and Proposition `prop:scajunction`.
Put the moving labels on the same tape as the two scalar
lists. They are passive during the scalar transports.
-/

namespace SectionConjecture.LogBound.EndpointFlags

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
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

variable (b : RegisterMatch.Layout Z S I d₀) (J : Type) [Fintype J]

/-- The moving label string and the full scalar label string. -/
abbrev Ambient (K : Region) :=
  Labels (Columns Z.moving.α K) J × Labels (b.shape.Wire → Word K) J

/-- Change the scalar labels alone. -/
def act (K : Region) :
    GL b.shape.Wire (Word K) →* Equiv.Perm (Ambient b J K) where
  toFun g := (Equiv.refl _).prodCongr (TorusCovariance.dual J b.shape (2 ^ K.len) g)
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

/-- One identification for all the modes accumulated before the
terminal correction. -/
structure Modes (t : Run b.shape (2 ^ K.len)) where
  base : Type
  split : t.labels ≃ base × Ambient b J K
  action : ∀ g x, split (t.act g x) = ((split x).1, act b J K g (split x).2)
  passive : ∀ u, (∀ g, u * act b J K g = act b J K g * u) →
    t.Passive (Ordered.repeatOn split u)

end
end SectionConjecture.LogBound.EndpointFlags
