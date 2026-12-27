import SectionConjecture.LogBound.PlaneAnchor.LimitWeight
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases

/-!
# The Hom quotient in the original tensor marking

A column with indices `n × Fin 2` represents a map from the rank-two
factor. Evaluating it on the basis `j,k` gives the pair of columns used
in `LimitWeight`. The factorization on central classes holds over the
rational numbers before any extension of scalars or arithmetic transport.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitColumns

open Matrix
open scoped Kronecker

variable {𝕜 : Type*} [Field 𝕜] {n c : Type*}

/-- The two chosen columns in the original Legendre marking. -/
def frame (j k : Fin 2 → 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  (Matrix.of ![j,k])ᵀ

/-- Separate the two entries of the second tensor index. -/
private def split : (n × Fin 2 → 𝕜) ≃ₗ[𝕜] ((n → 𝕜) × (n → 𝕜)) where
  toFun x := (fun i => x (i, 0), fun i => x (i, 1))
  invFun z i := ![z.1 i.1, z.2 i.1] i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    funext ⟨i,t⟩
    fin_cases t <;> rfl
  right_inv z := rfl

variable [DecidableEq n]

/-- Matrix of evaluation on a column, in the order of `SectionFrame.onLine`. -/
def onLine (j : Fin 2 → 𝕜) : Matrix n (n × Fin 2) 𝕜 :=
  Matrix.of fun i t => if i = t.1 then j t.2 else 0

variable [Fintype n]

theorem onLine_apply (j : Fin 2 → 𝕜) (x : n × Fin 2 → 𝕜) (i : n) :
    (onLine j *ᵥ x) i = j ⬝ᵥ fun b => x (i,b) := by
  simp [onLine, mulVec, dotProduct, Fintype.sum_prod_type_right, ite_mul]

/-- The change from tensor coordinates to the evaluations at `j` and `k`. -/
def pair {j k : Fin 2 → 𝕜} (h : IsUnit (frame j k)) :
    (n × Fin 2 → 𝕜) ≃ₗ[𝕜] ((n → 𝕜) × (n → 𝕜)) :=
  let M := (1 : Matrix n n 𝕜) ⊗ₖ (frame j k)ᵀ
  have u : IsUnit M := Matrix.IsUnit.kronecker isUnit_one ((isUnit_transpose _).mpr h)
  (LinearEquiv.ofBijective M.mulVecLin
    ⟨mulVec_injective_iff_isUnit.mpr u, mulVec_surjective_iff_isUnit.mpr u⟩).trans split

theorem pair_apply {j k : Fin 2 → 𝕜} (h : IsUnit (frame j k)) (x : n × Fin 2 → 𝕜) :
    pair h x = (onLine j *ᵥ x, onLine k *ᵥ x) := by
  let M := (1 : Matrix n n 𝕜) ⊗ₖ (frame j k)ᵀ
  change ((fun i => (M *ᵥ x) (i,0)), fun i => (M *ᵥ x) (i,1)) = _
  apply Prod.ext <;> funext i <;>
    simp [M, frame, onLine, mulVec, dotProduct, kroneckerMap_apply, one_apply, ite_mul]

/-- Evaluation of a Kronecker product. -/
theorem onLine_kronecker [Fintype c] [DecidableEq c] (C : Matrix n c 𝕜)
    (D : Matrix (Fin 2) (Fin 2) 𝕜) (j : Fin 2 → 𝕜) :
    onLine j * (C ⊗ₖ D) = C * onLine (Dᵀ *ᵥ j) := by
  ext i p
  simp [mul_apply, Fintype.sum_prod_type_right, onLine, kroneckerMap_apply,
    mul_ite, mulVec, dotProduct, mul_comm, mul_left_comm]
  rw [_root_.mul_add]

/-- The logarithm on the Hom system, with the dual on the second factor. -/
def homLog (A : Matrix n n 𝕜) (L : Matrix (Fin 2) (Fin 2) 𝕜) :
    Matrix (n × Fin 2) (n × Fin 2) 𝕜 :=
  A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜) - (1 : Matrix n n 𝕜) ⊗ₖ Lᵀ

/-- The projection is expressed in the original tensor basis. -/
def projection (A : Matrix n n 𝕜) (j k : Fin 2 → 𝕜) (a : 𝕜) :
    Matrix n (n × Fin 2) 𝕜 :=
  onLine j + a⁻¹ • (A * onLine k)

theorem projection_apply (A : Matrix n n 𝕜) (j k : Fin 2 → 𝕜) (a : 𝕜)
    (x : n × Fin 2 → 𝕜) :
    projection A j k a *ᵥ x = onLine j *ᵥ x + a⁻¹ • (A *ᵥ (onLine k *ᵥ x)) := by
  rw [projection, add_mulVec, smul_mulVec, ← mulVec_mulVec]

theorem onLine_homLog (A : Matrix n n 𝕜) (L : Matrix (Fin 2) (Fin 2) 𝕜)
    (j : Fin 2 → 𝕜) : onLine j * homLog A L = A * onLine j - onLine (L *ᵥ j) := by
  rw [homLog, Matrix.mul_sub, onLine_kronecker, onLine_kronecker,
    transpose_one, one_mulVec, transpose_transpose, Matrix.one_mul]

omit [Fintype n] in
theorem onLine_smul (a : 𝕜) (j : Fin 2 → 𝕜) :
    onLine (n := n) (a • j) = a • onLine j := by
  ext i p
  simp [onLine, mul_ite]

omit [Fintype n] in
theorem onLine_zero : onLine (n := n) (0 : Fin 2 → 𝕜) = 0 := by
  ext i p
  simp [onLine]

/-- The hypotheses are in the fixed Betti coordinates of both factors. -/
def columns {A : Matrix n n 𝕜} {L : Matrix (Fin 2) (Fin 2) 𝕜}
    {j k : Fin 2 → 𝕜} {a : 𝕜} (sq : A ^ 2 = 0) (h : IsUnit (frame j k))
    (ha : a ≠ 0) (hj : L *ᵥ j = 0) (hk : L *ᵥ k = a • j) :
    LimitWeight.Columns (homLog A L) (projection A j k a) A.mulVecLin a where
  pair := pair h
  ne := ha
  sq u := by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← pow_two, sq, zero_mulVec]
  log x := by
    rw [pair_apply, pair_apply, mulVec_mulVec, mulVec_mulVec, onLine_homLog, onLine_homLog,
      hj, hk, onLine_zero, sub_zero, onLine_smul, sub_mulVec, smul_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  proj x := by
    rw [projection_apply, pair_apply]
    rfl

/-- The untransported factor identity used in the central arithmetic comparison. -/
theorem factor [Fintype c] [DecidableEq c] {A : Matrix n n 𝕜} {C : Matrix n c 𝕜}
    (h : A * C = 0) (j k : Fin 2 → 𝕜) (a : 𝕜) :
    projection A j k a * (C ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)) = C * onLine j := by
  rw [projection, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc A, onLine_kronecker,
    onLine_kronecker, transpose_one, one_mulVec, one_mulVec, ← Matrix.mul_assoc, h,
    Matrix.zero_mul, smul_zero, add_zero]

/-- The rational factor identity after the chosen change of quotient frame. -/
theorem factor_mul {y : Type*} [Fintype c] [DecidableEq c]
    {A : Matrix n n ℚ} {C : Matrix n c ℚ} (h : A * C = 0)
    (j k : Fin 2 → ℚ) (a : ℚ) (g : Matrix y n ℚ) :
    (g * projection A j k a) * (C ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) =
      (g * C) * onLine j := by
  rw [Matrix.mul_assoc, factor h, ← Matrix.mul_assoc]

section ScalarExtension

variable {𝕜' : Type*} [Field 𝕜'] (σ : 𝕜 →+* 𝕜')

omit [Fintype n] in
theorem map_onLine (v : Fin 2 → 𝕜) :
    (onLine (n := n) v).map σ = onLine (σ ∘ v) := by
  ext i p
  simp [onLine, apply_ite σ]

omit [Fintype n] in
theorem map_homLog (A : Matrix n n 𝕜) (L : Matrix (Fin 2) (Fin 2) 𝕜) :
    (homLog A L).map σ = homLog (A.map σ) (L.map σ) := by
  ext i p
  simp [homLog, kroneckerMap_apply, one_apply, apply_ite σ]

theorem map_projection (A : Matrix n n 𝕜) (j k : Fin 2 → 𝕜) (a : 𝕜) :
    (projection A j k a).map σ =
      projection (A.map σ) (σ ∘ j) (σ ∘ k) (σ a) := by
  rw [projection, Matrix.map_add σ (map_add σ),
    Matrix.map_smulₛₗ σ σ a⁻¹ (fun _ => map_mul σ _ _),
    Matrix.map_mul, map_onLine, map_onLine, map_inv₀, projection]

/-- Scalar extension preserves both matrices from the rational computation. -/
def columns_map {A : Matrix n n 𝕜} {L : Matrix (Fin 2) (Fin 2) 𝕜}
    {j k : Fin 2 → 𝕜} {a : 𝕜} (sq : A ^ 2 = 0) (h : IsUnit (frame j k))
    (ha : a ≠ 0) (hj : L *ᵥ j = 0) (hk : L *ᵥ k = a • j) :
    LimitWeight.Columns ((homLog A L).map σ) ((projection A j k a).map σ)
      (A.map σ).mulVecLin (σ a) := by
  rw [map_homLog, map_projection]
  refine columns ?_ ?_ (by simpa using ha) ?_ ?_
  · rw [pow_two, ← Matrix.map_mul, ← pow_two, sq, Matrix.map_zero _ (map_zero σ)]
  · have hf : (frame j k).map σ = frame (σ ∘ j) (σ ∘ k) := by
      ext i p
      fin_cases p <;> rfl
    rw [← hf]
    exact h.map σ.mapMatrix
  · funext i
    rw [← σ.map_mulVec, hj, Pi.zero_apply, map_zero, Pi.zero_apply]
  · funext i
    rw [← σ.map_mulVec, hk, Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply]
    rfl

end ScalarExtension

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

/-- The weight formula for the complexified rational projection in the selected
Betti frame. The forward inequality is the weight input for the turn. -/
theorem map_mw {y : Type*} {A : Matrix n n ℚ} {L : Matrix (Fin 2) (Fin 2) ℚ}
    {j k : Fin 2 → ℚ} {a : ℚ} (sq : A ^ 2 = 0) (h : IsUnit (frame j k))
    (ha : a ≠ 0) (hj : L *ᵥ j = 0) (hk : L *ᵥ k = a • j)
    (g : Matrix y n ℚ) (i : ℤ) :
    (mw ((homLog A L).map (algebraMap ℚ ℂ)) i).map
        ((g * projection A j k a).map (algebraMap ℚ ℂ)).mulVecLin =
      (LimitWeight.weight (A.map (algebraMap ℚ ℂ)).mulVecLin i).map
        (g.map (algebraMap ℚ ℂ)).mulVecLin := by
  rw [Matrix.map_mul]
  exact (columns_map (algebraMap ℚ ℂ) sq h ha hj hk).map_mw_mul _ _

end SectionConjecture.LogBound.PlaneAnchor.LimitColumns
