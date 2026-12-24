import SectionConjecture.LogBound.PolynomialFrames.Input
import SectionConjecture.LogBound.PolynomialFrames.Output

/-!
# Change on the whole encoded register

Sections 18 and 20 (`sec:code4`, `sec:mark5`). The full marking
change on the larger register restricts to the separate changes on
the original wires even when the output top degree has been omitted.
-/

namespace SectionConjecture.LogBound.PolynomialFrames

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
  (s : Shape) (h : 1 < s.D) (y : s.Y)

open Matrix TorusActions PolynomialCopies
variable (x : s.S → A) (D : I → s.Pin → A)

variable (χ : Aˣ) (v : s.Q → A) (z : s.Out → A)

/-- Projection onto the output commutes with the normalized change. -/
theorem out (u : s.Wire → A) :
    wire s χ v u ∘ Sum.inl = output s χ v (u ∘ Sum.inl) := by
  funext j
  rw [Function.comp_apply, wire_entry, Shape.idx_inl, Shape.transMat, output]
  simp [fromBlocks_mulVec]

/-- All the inputs and all outputs, with one generator and one offset tuple. -/
theorem complete :
    wire (model s h y I) χ v (entries s h y x D z) =
      entries s h y (factors s x χ) (pins s D χ v) (output s χ v z) := by
  have ht := input_eq (model s h y I) χ v (entries s h y x D z)
  have ho := out (model s h y I) χ v (entries s h y x D z)
  have hi : wire (model s h y I) χ v (entries s h y x D z) ∘ Sum.inr =
      inputs s h y (factors s x χ) (pins s D χ v) :=
    ht.trans (translated s h y x D χ v)
  funext j
  cases j with
  | inl o => exact congrFun ho o
  | inr i => exact congrFun hi i

/-- The whole register with the strict output cutoff remains inside the
image, even above rings which are not fields. -/
theorem stays {u : (model s h y I).Wire → A} (hu : Inside s h y I u) :
    Inside s h y I (wire (model s h y I) χ v u) := by
  rcases hu with ⟨a, B, z, hz, rfl⟩
  exact ⟨_, _, _, short s χ v z hz, complete s h y a B χ v z⟩

end
end SectionConjecture.LogBound.PolynomialFrames
