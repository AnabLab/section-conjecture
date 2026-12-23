import Mathlib.RingTheory.Etale.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# A unit equation for a double cover

Lemma C.1 (`lem:onedisk`), closed disk step. We need a single
generator on the entire disk, including the value at its centre.
The algebra may be split. Ring maps with prescribed restriction let
us use the same presentation for evaluation and for restriction.
-/

namespace SectionConjecture.LogBound.Radii

noncomputable section

variable {A B T : Type} [CommRing A] [CommRing B] [CommRing T] [Algebra A B]

/-- A point of the cover above a specified base map. -/
def Over (r : A →+* T) (g : B →+* T) : Prop :=
  ∀ a, g (algebraMap A B a) = r a

/-- A presentation by one square root, expressed by its universal property. -/
def SquarePresentation (f : A) (y : B) : Prop :=
  y ^ 2 = algebraMap A B f ∧
  ∀ (S : Type) [CommRing S] (r : A →+* S) (z : S), z ^ 2 = r f →
    ∃! g : B →+* S, Over r g ∧ g y = z

/-- Lemma C.1 (`lem:onedisk`), the Kummer equation of a double cover
over a principal ideal domain with 2 invertible. One can take a basis
of the trace-zero summand. Étaleness makes its square a unit. -/
theorem double_cover [IsDomain A] [IsPrincipalIdealRing A] (h₂ : IsUnit (2 : A))
    [Module.Finite A B] [Module.Free A B] [Algebra.Etale A B]
    (rank : Module.finrank A B = 2) :
    ∃ f : A, IsUnit f ∧ ∃ y : B, SquarePresentation f y := by
  sorry

end
end SectionConjecture.LogBound.Radii
