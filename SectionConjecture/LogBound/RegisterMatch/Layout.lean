import SectionConjecture.LogBound.PolynomialFrames.Joined
import SectionConjecture.LogBound.FlagChanges.Common

/-!
# Match the two scalar lists with the simultaneous frame

Section 16 (`sec:merge`) and §18 (`sec:code4`). The polynomial
and equation inputs occur once. The other scalar inputs and
output are duplicated on the two lists.
-/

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

/-- The degree-zero positions of the two lists, excluding the equations. -/
abbrev Row (Z : Systems) := Unit ⊕ Z.inputs.α ⊕ Z.inputs.α

/-- All the coordinates, before imposing any central conditions. -/
abbrev Register (Z : Systems) (K : Region) := Z.shape.long K × Z.shape.short K

/-- Ordering and indices of the slots in the scalar model. The
chosen anchor is a coordinate of the original torus chart. -/
structure Layout (Z : Systems) (S : Polylogarithm.Shape) (I : Type) (d₀ : ℕ) where
  dup : Z.duplicate.α ≃ I × S.Pin
  slots : S.S ≃ Z.equations.α ⊕ Bool × Row Z
  sides : S.O ≃ Bool
  coeff : Mon S.Q d₀ ≃ Z.output.α
  common : ∀ j, S.index j = S.D
  anchor : S.Y
  positive : 1 < S.D
  degree : d₀ < S.R

/-- Read all scalar inputs on a single side in the order C, X, N. -/
def row (z : Z.shape.short K) : Row Z → Word K :=
  Sum.elim (fun _ => z.1) (Sum.elim z.2.1 z.2.2.1)

/-- The two output polynomials occupy distinct positions. -/
def side (u : Register Z K) (b : Bool) : Z.shape.short K :=
  if b then u.2 else u.1.2

/-- Extract the D entries before imposing equality with the moving copy. -/
def duplicate (u : Register Z K) : Columns Z.duplicate.α K :=
  fun i => u.1.1.1 (.inr i)

namespace Layout

variable (b : Layout Z S I d₀)

/-- The single model used for the whole set of scalar operations. -/
abbrev shape := PolynomialCopies.model S b.positive b.anchor I

/-- Equation variables occur once, ordinary scalar inputs twice. -/
def scalars (u : Register Z K) : S.S → Word K :=
  (Sum.elim u.1.1.2 (fun p : Bool × Row Z => row (side u p.1) p.2)) ∘ b.slots

/-- The two output lists in monomial coordinates. -/
def outputs (u : Register Z K) (o : S.O) : Mon S.Q d₀ → Word K :=
  fun j => (side u (b.sides o)).2.2.2 (b.coeff j)

/-- Read all scalar columns in the single pinned wire model. -/
def scalarWire (u : Register Z K) : b.shape.Wire → Word K :=
  PolynomialFrames.joined S b.positive b.anchor b.dup (b.scalars u) (duplicate u) (b.outputs u)

/-- The scalar component is in the prescribed smaller register. -/
theorem inside (u : Register Z K) :
    PolynomialCopies.Inside S b.positive b.anchor I (b.scalarWire u) :=
  PolynomialFrames.inside S b.positive b.anchor b.dup (b.scalars u) (duplicate u) (b.outputs u)
    b.degree

end Layout

end
end SectionConjecture.LogBound.RegisterMatch
