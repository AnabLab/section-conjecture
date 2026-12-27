import SectionConjecture.LogBound.PlaneAnchor.WaistCoordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Basic

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Graph

open Matrix

/-- Evaluate an edge vector with coefficients in a ring against the
fundamental cycles. -/
theorem waistCoordinates_map_apply {I : Type} [Fintype I] [DecidableEq I] {R : Type*}
    [Ring R] (p : I → ℤ) (z : Option I → R) (i : I) :
    (((crossingColumns p).map (algebraMap ℤ R)).transpose *ᵥ z) i =
      z (some i) - p i * z none := by
  simp [Matrix.mulVec, dotProduct, crossingColumns, Fintype.sum_option, neg_add_eq_sub]

/-- Over a commutative ring, too, the only relations on waist circles are the
component relations. -/
theorem waistCoordinates_map_ker {I : Type} [Fintype I] [DecidableEq I] {R : Type*}
    [CommRing R] (p : I → ℤ) :
    LinearMap.ker ((crossingColumns p).map (algebraMap ℤ R)).transpose.mulVecLin =
      LinearMap.range ((twoIncidence p).map (algebraMap ℤ R)).transpose.mulVecLin := by
  ext z
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · -- Zero waist coordinates force `z = z none • (1, p)`; take potentials `z none` and `0`.
    intro hz
    refine ⟨fun v => if v = true then z none else 0, funext fun e => ?_⟩
    cases e with
    | none => simp [Matrix.mulVec, dotProduct, twoIncidence]
    | some i =>
      have h : _ = (0 : R) := congrFun hz i
      rw [waistCoordinates_map_apply, sub_eq_zero] at h
      simpa [Matrix.mulVec, dotProduct, twoIncidence] using h.symm
  · rintro ⟨w, rfl⟩
    funext i
    rw [waistCoordinates_map_apply]
    simp [Matrix.mulVec, dotProduct, twoIncidence]
    ring

/-- A jump is defined modulo a constant on each component. A fundamental
cycle evaluates it on its own edge and returns on the tree if necessary.
Allow evaluation in an extension field, for example the complex numbers. -/
theorem jump_pairing {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
    (σ : K →+* L) (p : I → ℤ) (z : I → Option I → K)
    (M : Matrix I I L)
    (read : ∀ i j, M i j = σ (z j (some i) - (p i : K) * z j none)) :
    let B := (twoIncidence p).map (algebraMap ℤ K)
    let R := LinearMap.range B.transpose.mulVecLin
    IsUnit M ↔ LinearIndependent K (fun j => R.mkQ (z j)) := by
  intro B R
  -- `M` is the image under `σ` of the matrix `N` of waist coordinates of the `z j`.
  let N : Matrix I I K := Matrix.of fun i j => z j (some i) - (p i : K) * z j none
  have hM : M = N.map σ := Matrix.ext read
  -- The waist coordinates vanish exactly on `R`, so they descend injectively to the quotient.
  have hker := waistCoordinates_map_ker (R := K) p
  have hcol : N.col = R.liftQ _ hker.ge ∘ fun j => R.mkQ (z j) := by
    ext j i
    exact (waistCoordinates_map_apply p (z j) i).symm
  rw [← LinearMap.linearIndependent_iff _ (Submodule.ker_liftQ_eq_bot _ _ hker.ge hker.le),
    ← hcol, Matrix.linearIndependent_cols_iff_isUnit, hM, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, map_ne_zero]

end SectionConjecture.LogBound.PlaneAnchor.Graph
