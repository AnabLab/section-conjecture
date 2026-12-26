import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Analysis.Complex.Basic

/-!
# Spanning a matrix algebra with two diagonal matrices and a twist

Let `S` be a set of complex square matrices that contains the identity and is closed under
multiplication. If `S` contains two diagonal matrices whose pairs of diagonal entries separate
the indices, and a matrix with no zero off-diagonal entry, then the linear span of `S` is the
whole matrix algebra. We also show that if a matrix `B` with a nonzero entry in every row
satisfies `D * B * D = B` for both diagonal matrices `D`, then every coordinate of `B *ᵥ v` is
nonzero whenever every coordinate of `v` is.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- If `z ∈ D` and `z i ≠ z j`, then some `g ∈ D` has `g i = 1` and `g j = 0`. -/
private lemma exists_mem_one_zero {D : Subalgebra ℂ (ι → ℂ)} {z : ι → ℂ} (hz : z ∈ D)
    {i j : ι} (h : z i ≠ z j) : ∃ g ∈ D, g i = 1 ∧ g j = 0 :=
  ⟨(z i - z j)⁻¹ • (z - algebraMap ℂ (ι → ℂ) (z j)),
    D.smul_mem (D.sub_mem hz (D.algebraMap_mem _)) _, by simp [sub_ne_zero.mpr h], by simp⟩

/-- The two diagonal monodromies distinguish every line. A third group element
has no zero off-diagonal entries in this basis. -/
theorem span_full (S : Set (Matrix ι ι ℂ))
    (one : (1 : Matrix ι ι ℂ) ∈ S)
    (mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (x y : ι → ℂ) (hx : diagonal x ∈ S) (hy : diagonal y ∈ S)
    (sep : Function.Injective fun i => (x i, y i))
    (T : Matrix ι ι ℂ) (ht : T ∈ S)
    (nz : ∀ i j, i ≠ j → T i j ≠ 0) :
    Submodule.span ℂ S = ⊤ := by
  -- The span is a subalgebra `A`, since `S` is closed under multiplication.
  let A := (Submodule.span ℂ S).toSubalgebra (Submodule.subset_span one) fun a b ha hb => by
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    exact Submodule.span_mono (Set.mul_subset_iff.mpr mul) h
  have hS : ∀ a ∈ S, a ∈ A := fun a ha => Submodule.subset_span ha
  -- The diagonal part `D` of `A` contains every coordinate projector.
  let D := A.comap (diagonalAlgHom ℂ)
  have hproj : ∀ i, single i i (1 : ℂ) ∈ A := by
    intro i
    have hg : ∀ j ≠ i, ∃ g ∈ D, g i = 1 ∧ g j = 0 := by
      intro j hj
      by_cases hxij : x i = x j
      · exact exists_mem_one_zero (hS _ hy) fun hyij => hj (sep (Prod.ext hxij hyij)).symm
      · exact exists_mem_one_zero (hS _ hx) hxij
    choose! g hgD hgi hgj using hg
    have hprod : ∏ j ∈ Finset.univ.erase i, g j = Pi.single i 1 := by
      funext k
      rw [Finset.prod_apply]
      by_cases hk : k = i
      · subst hk
        rw [Pi.single_eq_same]
        exact Finset.prod_eq_one fun j hj => hgi j (Finset.ne_of_mem_erase hj)
      · rw [Pi.single_eq_of_ne hk]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) (hgj k hk)
    rw [← diagonal_single, ← hprod]
    exact D.prod_mem fun j hj => hgD j (Finset.ne_of_mem_erase hj)
  -- Sandwiching `T` between two projectors gives the remaining matrix units.
  have hunit : ∀ i j (c : ℂ), single i j c ∈ A := by
    intro i j c
    have h1 : single i j (1 : ℂ) ∈ A := by
      by_cases hij : i = j
      · subst hij
        exact hproj i
      · have h := A.smul_mem (A.mul_mem (A.mul_mem (hproj i) (hS T ht)) (hproj j)) (T i j)⁻¹
        rwa [single_mul_mul_single, one_mul, mul_one, smul_single, smul_eq_mul,
          inv_mul_cancel₀ (nz i j hij)] at h
    have h := A.smul_mem h1 c
    rwa [smul_single, smul_eq_mul, mul_one] at h
  refine Submodule.eq_top_iff'.mpr fun M => ?_
  rw [matrix_eq_sum_single M]
  exact A.sum_mem fun i _ => A.sum_mem fun j _ => hunit i j _

/-- A nondegenerate invariant pairing exchanges opposite characters.
Every entry of the paired vector is nonzero. -/
theorem opposite (x y : ι → ℂ)
    (sep : Function.Injective fun i => (x i, y i))
    (B : Matrix ι ι ℂ)
    (invx : ∀ i j, x i * x j * B i j = B i j)
    (invy : ∀ i j, y i * y j * B i j = B i j)
    (row : ∀ i, ∃ j, B i j ≠ 0)
    (v : ι → ℂ) (hv : ∀ j, v j ≠ 0) :
    ∀ i, (B *ᵥ v) i ≠ 0 := by
  intro i
  obtain ⟨j, hj⟩ := row i
  -- A nonzero entry `B i k` forces the characters at `k` to be inverse to those at `i`.
  have hinv : ∀ k, B i k ≠ 0 → (x k, y k) = ((x i)⁻¹, (y i)⁻¹) := fun k hk =>
    Prod.ext (inv_eq_of_mul_eq_one_right ((mul_eq_right₀ hk).mp (invx i k))).symm
      (inv_eq_of_mul_eq_one_right ((mul_eq_right₀ hk).mp (invy i k))).symm
  -- So row `i` of `B` has a single nonzero entry, in column `j`.
  have hrow : B i = Pi.single j (B i j) := by
    funext k
    by_cases hk : k = j
    · rw [hk, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hk]
      by_contra hk0
      exact hk (sep ((hinv k hk0).trans (hinv j hj).symm))
  show B i ⬝ᵥ v ≠ 0
  rw [hrow, single_dotProduct]
  exact mul_ne_zero hj (hv j)

end SectionConjecture.LogBound.PlaneAnchor.Fermat
