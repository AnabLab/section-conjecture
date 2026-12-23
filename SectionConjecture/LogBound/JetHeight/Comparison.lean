import SectionConjecture.LogBound.JetHeight.Coordinates
import SectionConjecture.LogBound.JetHeight.Shift

/-!
# Ordinary matrices represent the Taylor rows of Lemma 12.2

Compute the coefficients over the algebraic field of the centre.
After an embedding into the complex numbers, the matrix gives the
images in the rank calculation in precisely the displacement basis.
-/

open MvPolynomial Module

namespace SectionConjecture.LogBound.JetHeight

open Equations.Jet

noncomputable section

variable {k L M σ τ : Type} [Field k] [Field L] [Field M]

/-- Translation commutes with applying an embedding to the
coefficients and the centre. -/
theorem map_shift (e : L →+* M) (z : σ → L) (p : MvPolynomial σ L) :
    MvPolynomial.map e (shift z p) = shift (e ∘ z) (MvPolynomial.map e p) := by
  have h : (MvPolynomial.map e).comp (shift z).toRingHom =
      (shift (e ∘ z)).toRingHom.comp (MvPolynomial.map e) := by
    apply ringHom_ext
    · intro a
      simp [shift]
    · intro j
      simp [shift]
  exact DFunLike.congr_fun h p

/-- Projection of the translated polynomial is exactly the ambient jet. -/
theorem proj_shift (d : ℕ) (z : σ → L) (p : MvPolynomial σ L) :
    Ambient.proj L σ d (shift z p) = Ambient.taylor d z p := by
  have h : (Ambient.proj L σ d).comp (shift z) = Ambient.taylor d z := by
    apply algHom_ext
    intro j
    simp [shift, Ambient.taylor, Ambient.coord, Ambient.delta]
    exact (Ambient.proj L σ d).commutes (z j)
  exact DFunLike.congr_fun h p

/-- The entry of one equation at an algebraic centre, before
extending the coefficients to ℂ. -/
def matrix (d : ℕ) (f : k →+* L) (z : σ → L) (p : τ → MvPolynomial σ k) :
    Matrix τ (Column σ d) L :=
  Matrix.of fun j m => AddMonoidAlgebra.coeff (shift z (MvPolynomial.map f (p j))) m.val

/-- The ordinary matrix is compatible with every coefficient embedding. -/
theorem map_matrix (d : ℕ) (e : L →+* M) (f : k →+* L) (z : σ → L) (p : τ → MvPolynomial σ k) :
    (matrix d f z p).map e = matrix d (e.comp f) (e ∘ z) p := by
  ext j m
  simp only [matrix, Matrix.map_apply, Matrix.of_apply, ← coeff_map, map_shift, map_map]

variable {d : ℕ} [Fintype (Column σ d)]

/-- The coefficient array of one equation is the row of its Taylor image. -/
theorem row (f : k →+* L) (z : σ → L) (p : τ → MvPolynomial σ k) (j : τ) :
    (matrix d f z p).row j = coordinates (Ambient.taylor d z (MvPolynomial.map f (p j))) := by
  rw [← proj_shift]
  funext m
  exact (read_proj _ _).symm

/-- Equality with the span dimension used in the division theorem.
The same algebraic matrix is used at every complex embedding. -/
theorem rank [Algebra k L] [Finite τ] (e : L →+* ℂ) (z : σ → L) (p : τ → MvPolynomial σ k) :
    ((matrix d (algebraMap k L) z p).map e).rank = finrank ℂ (images d e z p) := by
  rw [map_matrix, Matrix.rank_eq_finrank_span_row,
    ← (coordinates (σ := σ) (d := d)).finrank_map_eq (images d e z p),
    images, Submodule.map_span, ← Set.range_comp]
  rw [funext (row (d := d) (e.comp (algebraMap k L)) (e ∘ z) p)]
  rfl

end
end SectionConjecture.LogBound.JetHeight
