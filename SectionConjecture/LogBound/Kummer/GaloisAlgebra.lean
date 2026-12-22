import SectionConjecture.LogBound.Kummer.Denominators
import SectionConjecture.LogBound.Kummer.Average
import SectionConjecture.LogBound.Kummer.Restriction
import Mathlib.RingTheory.Adjoin.Basic

/-!
# The fixed Galois algebra in Proposition 11.1 (`prop:kummer2`)

Use the subgroup acting trivially modulo four from the outset.
Faltings's semisimplicity is expressed for the module itself. Its
faithful action implies that the image algebra is semisimple. The
commutant condition concerns only the fixed number field.
-/

open Module

namespace SectionConjecture.LogBound.Kummer.Two

noncomputable section

variable {V G : Type} [AddCommGroup V] [Module ℤ_[2] V] [Group G]

/-- Part of the integral image acting trivially modulo four. -/
def principal (σ : G →* Module.End ℤ_[2] V) : Submonoid (Module.End ℤ_[2] V) where
  carrier := {a | Square.Near a ∧ ∃ g, σ g = a}
  one_mem' := ⟨⟨0, by simp⟩, 1, map_one _⟩
  mul_mem' := by
    rintro a b ⟨ha, g, rfl⟩ ⟨hb, h, rfl⟩
    exact ⟨ha.mul hb, g * h, map_mul σ _ _⟩

abbrev GaloisAlgebra (σ : G →* Module.End ℤ_[2] V) :=
  Algebra.adjoin ℚ_[2] (↑((principal σ).map (extend V)) :
    Set (Module.End ℚ_[2] (Rational V)))

theorem galoisAlgebra_span (σ : G →* Module.End ℤ_[2] V) :
    (GaloisAlgebra σ).toSubmodule =
      Submodule.span ℚ_[2] ((extend V) '' (principal σ : Set _)) := by
  rw [GaloisAlgebra, Algebra.adjoin_eq_span, Submonoid.closure_eq, Submonoid.coe_map]

/-- The two conclusions of Faltings used here. The set E consists of
the integral endomorphisms acting on the Tate module. The commutant
inclusion in this direction suffices. -/
structure RationalControl (σ : G →* Module.End ℤ_[2] V)
    (E : Set (Module.End ℤ_[2] V)) : Prop where
  semisimple : IsSemisimpleModule (GaloisAlgebra σ) (Rational V)
  commutant : ∀ X : Module.End ℚ_[2] (Rational V),
    (∀ a ∈ principal σ, extend V a * X = X * extend V a) →
      X ∈ Submodule.span ℚ_[2] ((extend V) '' E)

theorem semisimple_of_action {K W : Type} [Field K] [AddCommGroup W]
    [Module K W] [Module.Finite K W] (A : Subalgebra K (Module.End K W))
    (hs : IsSemisimpleModule A W) : IsSemisimpleRing A := by
  let b := Module.finBasis K W
  let f : A →ₗ[A] (Fin (finrank K W) → W) := {
    toFun a i := a.val (b i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  have h : Function.Injective f := by
    intro x y e
    exact Subtype.ext (b.ext (fun i => congrFun e i))
  exact IsSemisimpleModule.of_injective f h

end
end SectionConjecture.LogBound.Kummer.Two
