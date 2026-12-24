import SectionConjecture.LogBound.PolynomialCopies.Centres

/-!
# The output cutoff in the pinned matrices

Section 18 (`sec:code4`). The pinned degree parameter bounds the
index of every input and allows that degree also on the output.
The output with degree strictly smaller is preserved. In particular,
for offset R and input degree R − 1 one can use parameter 2R − 1.
-/

namespace SectionConjecture.LogBound.PolynomialCopies

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
  (s : Shape) (h : 1 < s.D) (y : s.Y)

variable (p : s.O → s.S → MonomialWeights s.Q) (w : s.O → I → MonomialWeights s.Q)

open Matrix
variable (x : s.S → A) (D : I → s.Pin → A)

variable {F : (model s h y I).Lifts A} (z : s.Out → A)

/-- Output polynomials of degree strictly below the common upper index. -/
def Short (z : s.Out → A) : Prop := ∀ o, (s.outPoly z o).totalDegree < s.R

/-- The separate output translation preserves this degree cutoff. -/
theorem short_centres (v : s.Q → A) (hz : Short s z) : Short s (s.outMat v *ᵥ z) := by
  intro o
  rw [Shape.outPoly_outMat]
  exact (totalDegree_translate_le ..).trans_lt (hz o)

/-- Include just the output, scalar list and original D blocks. -/
def entries : (model s h y I).Wire → A := Sum.elim z (inputs s h y x D)

/-- On input, inverse frame transport only changes the centres. -/
theorem inverse (v : s.Q → A) :
    ((model s h y I).model v F)⁻¹.val *ᵥ entries s h y x D z =
      entries s h y x (recenter s D (-v))
        (s.outMat (-v) *ᵥ z + (model s h y I).cross F *ᵥ inputs s h y x (recenter s D (-v))) := by
  rw [Shape.inv_model_mulVec]
  change Sum.elim
    (s.outMat (-v) *ᵥ z + (model s h y I).cross F *ᵥ
      ((model s h y I).inMat (-v) *ᵥ inputs s h y x D))
    ((model s h y I).inMat (-v) *ᵥ inputs s h y x D) = _
  rw [centres]
  rfl

/-- The operation into the common output does not use the extra
top degree, for arbitrary input vectors. -/
theorem short_add (hF : (model s h y I).Low F) (hz : Short s z) :
    Short s (z + (model s h y I).cross F *ᵥ inputs s h y x D) := by
  intro o
  let t := model s h y I
  let u := inputs s h y x D
  change (t.outPoly (z + t.cross F *ᵥ u) o).totalDegree < t.R
  have ha : t.outPoly (z + t.cross F *ᵥ u) o =
      t.outPoly z o + t.outPoly (t.cross F *ᵥ u) o :=
    map_add fromCoeffs _ _
  rw [ha, hF.outPoly_cross]
  exact (totalDegree_add ..).trans_lt (max_lt (hz o) (hF.applyOp ..))

end
end SectionConjecture.LogBound.PolynomialCopies
