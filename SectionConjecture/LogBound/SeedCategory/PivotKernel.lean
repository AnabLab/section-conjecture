import SectionConjecture.LogBound.SeedCategory.PivotStrata

/-!
# Kernel columns from a maximal minor

For #2721, StandardTree item 1. The expression defining the columns is polynomial
in the entries of A. It can therefore be formed over the ordinary coefficient ring
before specializing at either centre. No division in the coefficient ring is allowed.

Over a field, if the minor on rows `I` and columns `J` is nonzero and all minors of size
`k + 1` vanish, then `A = A_J · A_{IJ}⁻¹ · A_I` (Schur complement, `schur_adjugate`). Hence
`A · kernelColumns A I J = 0`, and `kernelColumns A I J` acts on the kernel of `A` as
multiplication by the minor (`range_kernelColumns`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open scoped Matrix

variable {m r : Type} [Fintype m] [Fintype r] [DecidableEq r]

/-- Denominator-cleared projection onto the kernel, indexed by a pivot. -/
def kernelColumns {S : Type} [CommRing S] (A : Matrix m r S)
    {k : ℕ} (I : Fin k → m) (J : Fin k → r) : Matrix r r S :=
  minor A I J • (1 : Matrix r r S) -
    (1 : Matrix r r S).submatrix id J * (A.submatrix I J).adjugate * A.submatrix I id

omit [Fintype m] [Fintype r] [DecidableEq r] in
/-- **Schur complement.** If the minor of `A` on rows `I` and columns `J` is nonzero and all
minors of size `k + 1` vanish, then `A_J · adj A_{IJ} · A_I = minor A I J • A`. Each entry
`A a b` is read off the vanishing minor on rows `I, a` and columns `J, b`. -/
theorem schur_adjugate {L : Type} [Field L] (A : Matrix m r L) {k : ℕ} (I : Fin k → m)
    (J : Fin k → r) (hp : minor A I J ≠ 0)
    (hr : ∀ (I' : Fin (k + 1) → m) (J' : Fin (k + 1) → r), minor A I' J' = 0) :
    A.submatrix id J * (A.submatrix I J).adjugate * A.submatrix I id = minor A I J • A := by
  set M := A.submatrix I J with hM
  have hdet0 : M.det ≠ 0 := hp
  have : Invertible M := M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet0)
  have hadj : M.adjugate = M.det • M⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdet0, one_smul]
  have hA : A = A.submatrix id J * M⁻¹ * A.submatrix I id := by
    ext a b
    let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
    let I' : Fin (k + 1) → m := fun x => Sum.elim I (fun _ => a) (e.symm x)
    let J' : Fin (k + 1) → r := fun x => Sum.elim J (fun _ => b) (e.symm x)
    have h0 := hr I' J'
    have hblk : (A.submatrix I' J').submatrix e e = Matrix.fromBlocks M
        (Matrix.of fun s (_ : Fin 1) => A (I s) b) (Matrix.of fun (_ : Fin 1) u => A a (J u))
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => A a b) := by
      ext (s | s) (u | u) <;> simp [I', J', M, e]
    rw [minor, ← Matrix.det_submatrix_equiv_self e, hblk, Matrix.det_fromBlocks₁₁,
      Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_left hdet0
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, sub_eq_zero] at h1
    rw [h1]
    simp [Matrix.mul_apply]
  rw [hadj, Matrix.mul_smul, Matrix.smul_mul, ← hA]
  rfl

set_option linter.unusedSectionVars false in
/-- Over a field, a nonzero maximal minor makes these columns span the whole kernel.
The empty pivot is allowed. -/
theorem range_kernelColumns {L : Type} [Field L] (A : Matrix m r L)
    {k : ℕ} (I : Fin k → m) (J : Fin k → r) (hp : minor A I J ≠ 0)
    (hr : ∀ (I' : Fin (k + 1) → m) (J' : Fin (k + 1) → r), minor A I' J' = 0) :
    LinearMap.range (kernelColumns A I J).mulVecLin = LinearMap.ker A.mulVecLin := by
  have hE : A * (1 : Matrix r r L).submatrix id J = A.submatrix id J := by
    ext a s
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hAK : A * kernelColumns A I J = 0 := by
    rw [kernelColumns, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hE, schur_adjugate A I J hp hr, sub_self]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hAK, Matrix.zero_mulVec]
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hI : A.submatrix I id *ᵥ v = 0 := funext fun s => congrFun hv (I s)
    have hK : kernelColumns A I J *ᵥ v = minor A I J • v := by
      rw [kernelColumns, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hI, Matrix.mulVec_zero, sub_zero]
    refine ⟨(minor A I J)⁻¹ • v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hK, smul_smul, inv_mul_cancel₀ hp, one_smul]

end SectionConjecture.LogBound.SeedCategory.Pivot
