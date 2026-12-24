import SectionConjecture.LogBound.PolynomialCopies.Variables

/-!
# Integral coefficient lists for the repeated inputs

Section 16 (`sec:merge`). The independent coefficient lists
embed as a split submodule of one block of the pinned model.
-/

namespace SectionConjecture.LogBound.PolynomialCopies

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A Y I Q : Type} [CommRing A] (y : Y)

variable [Fintype I] [Finite Y] {d : ℕ}

/-- Write the family into the formal coefficient vector. -/
def pack : (I → Mon Y d → A) →ₗ[A] (Mon (Y ⊕ I) (d + 1) → A) where
  toFun x := coeffVec (d + 1) (join y fun i => fromCoeffs (x i))
  map_add' x z := by
    simp only [Pi.add_apply, map_add, join, term, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, map_smul, join, term, mul_smul_comm,
      ← Finset.smul_sum, RingHom.id_apply]

/-- No high coefficient is lost in writing the family. -/
theorem expand (x : I → Mon Y d → A) :
    fromCoeffs (pack y x) = join y fun i => fromCoeffs (x i) :=
  fromCoeffs_coeffVec (degree y _ (fun i => totalDegree_fromCoeffs (x i)))

/-- Extract all the coefficients on one block, still using integral maps. -/
def unpack (z : Mon (Y ⊕ I) (d + 1) → A) (i : I) : Mon Y d → A :=
  coeffVec d (extract y i (fromCoeffs z))

/-- The coefficient extraction splits the inclusion. -/
theorem left (x : I → Mon Y d → A) : unpack y (pack y x) = x := by
  funext i
  rw [unpack, expand, read, coeffVec_fromCoeffs]

/-- The packing is injective on entire families. -/
theorem faithful : Function.Injective (pack (A := A) (I := I) (d := d) y) :=
  Function.LeftInverse.injective (left y)

end
end SectionConjecture.LogBound.PolynomialCopies
