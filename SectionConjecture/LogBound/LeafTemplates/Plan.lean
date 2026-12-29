import SectionConjecture.LogBound.LeafTemplates.Fractions
import SectionConjecture.LogBound.LeafTemplates.Board
import SectionConjecture.LogBound.OperandLetters.Design

/-!
# The design with the actual geodesic and digit chords

Proof-TemplateProducts §§4–5. Keep both lists of sites and both
trees fixed before the choice of a board. The depth and the
clipping parameters are those of the template pair.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafTemplates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation
open HodgeBounds TapTemplates ValuedProducts
open AdmissibleGate AdmissibleGate.PermTrace
open scoped Alphabet

open VolumeComparison LeafPlacement

variable {R : Type} {k T C ζ : ℝ} {m : Menu} {r : R → List ℝ}

/-- One common temperature, chosen above any prescribed lower bound,
for both the moving and the reference templates. -/
theorem temperature [Finite R] (hk : 0 ≤ k) (m : Menu) (r : R → List ℝ)
    (hr : ∀ l, ∀ x ∈ r l, 0 ≤ x) (T₀ : ℝ) :
    ∃ T ≥ T₀, Fits (Sum.elim (sites k m) r) T := by
  apply fits
  rintro (l | l)
  · exact widths_nonneg hk _
  · exact hr l

variable (h : Fits (Sum.elim (sites k m) r) T)
    (E : SignalTerms.Tree R) (n : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)

/-- The point tree uses the occurrences of the meal. The additional
chords on both sides use the normalized widths at the same temperature. -/
def design : OperandLetters.Design where
  I := Slot (layout m)
  J := R
  point := tree (layout m)
  reference := E
  g l := (Sum.elim (sites k m) r l).length
  θ := h.angle
  half := h.half
  q := n
  C := C
  K := K
  ζ := ζ
  positive := hc
  step := hz

theorem design_left : (design h E n hc K hz).E false = left (layout m) R := rfl

theorem design_raw (l : Slot (layout m) ⊕ R) (j : Fin (Sum.elim (sites k m) r l).length) :
    ((design h E n hc K hz).θ l j : ℝ) * T = (Sum.elim (sites k m) r l).get j :=
  h.raw l j

end
end SectionConjecture.LogBound.LeafTemplates
