import SectionConjecture.LogBound.PolynomialFrames.Substitution

/-!
# The Tate scaling on the smaller output

Section 18 (`sec:code4`). The output below the upper index
is preserved even though the pinned shape permits one more degree.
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

/-- On the output the offset is zero, so only the degree contributes. -/
def output (j : s.Out) : A :=
  χ.val ^ j.2.val.degree * (s.outMat v *ᵥ z) j

/-- No new monomials appear after rescaling by degree. -/
theorem subset (o : s.O) :
    (s.outPoly (output s χ v z) o).support ⊆ (s.outPoly (s.outMat v *ᵥ z) o).support := by
  intro m hm
  have hm' : m.degree ≤ s.R :=
    (MvPolynomial.totalDegree_le_iff.mp (s.outPoly_le _ _) m hm)
  let j : Mon s.Q s.R := ⟨m, hm'⟩
  rw [mem_support_iff] at hm ⊢
  change coeff j.val (s.outPoly (output s χ v z) o) ≠ 0 at hm
  change coeff j.val (s.outPoly (s.outMat v *ᵥ z) o) ≠ 0
  rw [s.coeff_outPoly] at hm ⊢
  intro he
  exact hm (by rw [output, he, mul_zero])

/-- The smaller output survives under the full marking change. -/
theorem short (hz : Short s z) : Short s (output s χ v z) := by
  intro o
  apply lt_of_le_of_lt _ (short_centres s z v hz o)
  exact totalDegree_le_iff.mpr fun m hm => le_totalDegree (subset s χ v z o hm)

end
end SectionConjecture.LogBound.PolynomialFrames
