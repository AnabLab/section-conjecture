import SectionConjecture.LogBound.RegisterMatch.DigitLabels
import SectionConjecture.LogBound.EndpointFlags.Read

/-!
# Restriction of the measured labels at a change of marking

Sections 18 and 21 and Lemma 21.5. Read the full scalar digits together
with the moving digits. The measured alphabet has redundant coordinates,
but every original label is obtained, and the same restriction works for
all choices of endpoints.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.RegisterMatch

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

namespace Layout

variable (b : Layout Z S I d₀)

open Schanuel JointFlags TorusCovariance

/-- Keep the measured scalar alphabet until both strings of characters
are restricted to the original register. -/
def digitRead (u : ComplexDigits K.len Z.moving.α) (x : ComplexDigits K.len b.shape.Wire) :
    Labels (Register Z K) Bool :=
  b.read (digitLabels K.len Z.moving.α u) (digitLabels K.len b.shape.Wire x)

/-- Every original pair of characters occurs. -/
theorem digitRead_onto (z : Labels (Register Z K) Bool) :
    ∃ u x, b.digitRead (K := K) u x = z := by
  obtain ⟨v, w, h⟩ := b.onto z
  obtain ⟨u, rfl⟩ := (digitLabels K.len Z.moving.α).surjective v
  obtain ⟨x, rfl⟩ := (digitLabels K.len b.shape.Wire).surjective w
  exact ⟨u, x, h⟩

/-- The measured inverse transpose implements the normalized endpoint
change on the original labels. The moving change is independent. -/
theorem digitRead_between (a c : TorusActions.Endpoint (2 ^ K.len) y)
    (M : AddAut (Columns Z.moving.α K))
    (u : ComplexDigits K.len Z.moving.α) (x : ComplexDigits K.len b.shape.Wire) :
    b.digitRead (K := K)
      ((digitLabels K.len Z.moving.α).symm (labels M Bool (digitLabels K.len Z.moving.α u)))
      (ComplexDigits.dual (between (s := b.shape) a c) x) =
    labels (b.change a c M) Bool (b.digitRead (K := K) u x) := by
  rw [digitRead, AddEquiv.apply_symm_apply, digitLabels_dual, digitRead]
  apply b.transport a c M
  intro j v
  have h := TorusCovariance.pairing Bool (between (s := b.shape) a c)
    (digitLabels K.len b.shape.Wire x) j v
  rw [between, TorusCovariance.column] at h
  exact h

end Layout

end
end SectionConjecture.LogBound.RegisterMatch
