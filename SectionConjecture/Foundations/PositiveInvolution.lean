import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NoncommRing

/-!
# Positive involutions and the trace of the regular representation

Let `E` be a finite-dimensional algebra over an ordered field `K`, with a `K`-linear
anti-involution `σ`. If some trace form `τ : E → K` (`τ (x y) = τ (y x)`) is positive in the
sense that `τ (x σ(x)) > 0` for `x ≠ 0`, then so is the trace of the left regular representation.

The proof: `B (u, v) = τ (u σ(v)) + τ (v σ(u))` is a positive definite symmetric form for which
left multiplication by `σ(a)` is adjoint to left multiplication by `a`. In a `B`-orthogonal basis
`(eᵢ)`, `Tr (x σ(x)) = ∑ᵢ B (σ(x) eᵢ, σ(x) eᵢ) / B (eᵢ, eᵢ)`, a sum of nonnegative terms that do
not all vanish.

* `trace_mulLeft_mul_pos`: the statement over `K`.
* `exists_rat_trace_of_positive`: a trace form with values in a `ℚ`-algebra `M` whose values
  `τ (x σ(x))` are positive rationals yields a `ℚ`-valued one, so the first result applies.
-/

namespace SectionConjecture

open Module

section Field

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Ring E] [Algebra K E] [FiniteDimensional K E]

/-- If a trace form `τ` is positive for the anti-involution `σ` of a finite-dimensional
`K`-algebra, then so is the trace of the left regular representation. -/
theorem trace_mulLeft_mul_pos (σ : E →ₗ[K] E) (hσ : ∀ x y, σ (x * y) = σ y * σ x)
    (hσσ : ∀ x, σ (σ x) = x) (τ : E →ₗ[K] K) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hpos : ∀ x, x ≠ 0 → 0 < τ (x * σ x)) {x : E} (hx : x ≠ 0) :
    0 < LinearMap.trace K E (LinearMap.mulLeft K (x * σ x)) := by
  classical
  let B₀ : LinearMap.BilinForm K E := ((LinearMap.mul K E).compl₂ σ).compr₂ τ
  let B : LinearMap.BilinForm K E := B₀ + B₀.flip
  have hB (u v : E) : B u v = τ (u * σ v) + τ (v * σ u) := rfl
  have hsymm : B.IsSymm := ⟨fun u v => by rw [hB, hB, add_comm]; rfl⟩
  have hdiag (u : E) : B u u = 2 * τ (u * σ u) := by rw [hB, two_mul]
  have hBnn (u : E) : 0 ≤ B u u := by
    rw [hdiag]
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (mul_pos two_pos (hpos u hu)).le
  have hBpos (u : E) (hu : u ≠ 0) : 0 < B u u := by
    rw [hdiag]
    exact mul_pos two_pos (hpos u hu)
  -- Left multiplication by `σ a` is the `B`-adjoint of left multiplication by `a`.
  have hadj (a w u : E) : B (a * w) u = B w (σ a * u) := by
    rw [hB, hB, hσ, hσ, hσσ]
    simp only [mul_assoc]
    rw [hτ a, hτ (σ a)]
    simp only [mul_assoc]
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  have hrepr (w : E) (i : Fin (finrank K E)) :
      v.repr w i * B (v i) (v i) = B w (v i) := by
    conv_rhs => rw [← v.sum_repr w]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [map_smul, LinearMap.smul_apply, hv hji, smul_zero]
    · simp
  have hcoef (i : Fin (finrank K E)) :
      v.repr (x * σ x * v i) i = B (σ x * v i) (σ x * v i) / B (v i) (v i) := by
    have hi := hBpos _ (v.ne_zero i)
    rw [eq_div_iff hi.ne', hrepr, mul_assoc, hadj]
  rw [LinearMap.trace_eq_matrix_trace K v, Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, hcoef]
  refine Finset.sum_pos' (fun i _ => div_nonneg (hBnn _) (hBnn _)) ?_
  by_contra! h
  have hzero (i : Fin (finrank K E)) : σ x * v i = 0 := by
    by_contra hne
    exact (h i (Finset.mem_univ i)).not_gt (div_pos (hBpos _ hne) (hBpos _ (v.ne_zero i)))
  have hσx : σ x = 0 := by
    have h1 : σ x * 1 = 0 := by
      rw [← v.sum_repr 1, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [mul_smul_comm, hzero, smul_zero]
    rwa [mul_one] at h1
  exact hx (by rw [← hσσ x, hσx, map_zero])

end Field

section Rat

variable {E M : Type*} [Ring E] [Algebra ℚ E] [Ring M] [Nontrivial M] [Algebra ℚ M]

/-- A `ℚ`-linear trace form `τ : E → M` whose values `τ (x σ(x))` are positive rationals gives a
`ℚ`-valued trace form `x ↦ τ (x + σ(x))` with the same positivity. -/
theorem exists_rat_trace_of_positive (σ : E →ₗ[ℚ] E) (hσ : ∀ x y, σ (x * y) = σ y * σ x)
    (hσσ : ∀ x, σ (σ x) = x) (τ : E →ₗ[ℚ] M) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hpos : ∀ x, x ≠ 0 → ∃ q : ℚ, 0 < q ∧ τ (x * σ x) = algebraMap ℚ M q) :
    ∃ τ' : E →ₗ[ℚ] ℚ, (∀ x y, τ' (x * y) = τ' (y * x)) ∧ ∀ x, x ≠ 0 → 0 < τ' (x * σ x) := by
  classical
  have hσ1 : σ 1 = 1 := by
    have h := hσ (σ 1) 1
    rwa [mul_one, hσσ, mul_one, eq_comm] at h
  let R : Submodule ℚ M := LinearMap.range (Algebra.linearMap ℚ M)
  have hdiag (x : E) : τ (x * σ x) ∈ R := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · obtain ⟨q, -, hq⟩ := hpos x hx
      exact ⟨q, hq.symm⟩
  let τs : E →ₗ[ℚ] M := τ ∘ₗ (LinearMap.id + σ)
  have hτs (w : E) : τs w = τ (w + σ w) := rfl
  have hmem (w : E) : τs w ∈ R := by
    have e : w + σ w = (w + 1) * σ (w + 1) - w * σ w - 1 * σ 1 := by
      rw [map_add, hσ1]
      noncomm_ring
    rw [hτs, e, map_sub, map_sub]
    exact R.sub_mem (R.sub_mem (hdiag _) (hdiag _)) (hdiag _)
  have hinj : Function.Injective (Algebra.linearMap ℚ M) := (algebraMap ℚ M).injective
  let e := LinearEquiv.ofInjective (Algebra.linearMap ℚ M) hinj
  let τ' : E →ₗ[ℚ] ℚ := e.symm.toLinearMap ∘ₗ τs.codRestrict R hmem
  have hτ' (w : E) : algebraMap ℚ M (τ' w) = τs w := by
    change ((e (e.symm ⟨τs w, hmem w⟩) : R) : M) = τs w
    rw [LinearEquiv.apply_symm_apply]
  refine ⟨τ', fun x y => hinj ?_, fun x hx => ?_⟩
  · change algebraMap ℚ M (τ' (x * y)) = algebraMap ℚ M (τ' (y * x))
    rw [hτ', hτ', hτs, hτs, map_add, map_add, hσ, hσ, hτ x y, hτ (σ y)]
  · obtain ⟨q, hq, hτq⟩ := hpos x hx
    have h2 : τ' (x * σ x) = 2 * q := by
      apply hinj
      change algebraMap ℚ M (τ' (x * σ x)) = algebraMap ℚ M (2 * q)
      rw [hτ', hτs, hσ, hσσ, ← two_smul ℚ (x * σ x), map_smul, hτq, Algebra.smul_def, map_mul,
        map_ofNat]
    rw [h2]
    exact mul_pos two_pos hq

end Rat

end SectionConjecture
