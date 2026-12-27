import SectionConjecture.LogBound.RegularForms.Germs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inverting a regular matrix

Trperiod 779–815. If a matrix is invertible over the formal disk
and its entries restrict to regular germs, so do its inverse entries.
Use the adjugate and divide by the determinant.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

open MvPowerSeries Matrix

variable {k R J S I : Type} [Field k] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [Fintype I] [DecidableEq I]
  {q : R →ₐ[k] k} {f : R →ₐ[k] MvPowerSeries J k}

theorem inverse (hf : ∀ a, constantCoeff (f a) = q a)
    (φ : S →ₐ[k] MvPowerSeries J k) {M : Matrix I I S} (hu : IsUnit M)
    (h : ∀ i j, φ (M i j) ∈ germs q f) (i j : I) : φ (M⁻¹ i j) ∈ germs q f := by
  let A := germs q f
  let N : Matrix I I A := Matrix.of fun i j => ⟨φ (M i j), h i j⟩
  have he : A.val.mapMatrix N = φ.mapMatrix M := rfl
  have hd : φ M.det ∈ A := by
    rw [φ.map_det, ← he, ← A.val.map_det]
    exact N.det.property
  have ha : φ (M.adjugate i j) ∈ A := by
    change φ.mapMatrix M.adjugate i j ∈ A
    rw [φ.map_adjugate, ← he, ← A.val.map_adjugate]
    exact (N.adjugate i j).property
  have hdet := (isUnit_iff_isUnit_det M).mp hu
  have heq : M.det • M⁻¹ = M.adjugate := by
    calc
      M.det • M⁻¹ = (M.det • (1 : Matrix I I S)) * M⁻¹ := by rw [smul_mul_assoc, one_mul]
      _ = M.adjugate := by rw [← adjugate_mul, mul_assoc, mul_nonsing_inv _ hdet, mul_one]
  apply divide hf hd ha (hdet.map φ)
  rw [← map_mul]
  exact congrArg φ (congrFun (congrFun heq i) j)

end SectionConjecture.LogBound.RegularForms
