import SectionConjecture.LogBound.ValuedAction.Gate

/-!
# Permutations and passive extensions of valued gates

Equations (21.4) and (22.1). The transfer between presents
may depend on the window. A passive gate on the other coordinates
keeps its original two local bounds when repeated on any number
of frequencies.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedAction

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {R : Reg ι}
  [ValuedLatticeLaws]

namespace Gate

/-- Leave an unused letter or slot unchanged. -/
def identity (W : ValuedEnvironment ι) (R : Reg ι) : Gate W R where
  matrix _ := 1
  bounds := by
    refine ⟨0, .of_forall fun i => ?_, .of_forall fun i => ?_⟩ <;>
      rw [zero_div] <;> exact MatrixHeight.LocalBound.one

/-- The action of the identity gate on the component. -/
theorem fixed (x : ValuedOriginComponent W R) :
    (identity W R).act x = x :=
  Component.ext (ValuedLattice.push_one x.val)

omit [ValuedLatticeLaws] in
/-- Permutations have zero cost regardless of the cardinality. -/
theorem perm_bound {I : Type} [Fintype I] [DecidableEq I] (f : Equiv.Perm I) :
    MatrixHeight.LocalBound (.fin valuationPlace) 0 (f.pmat ℂ) := by
  have e : f.pmat ℂ = (1 : Matrix I I ℂ).submatrix f.symm id := by
    ext i j
    rw [Equiv.pmat_apply, submatrix_apply, one_apply]
    rfl
  rw [e]
  exact MatrixHeight.LocalBound.one.submatrix f.symm.injective Function.injective_id

/-- The specified permutation as an isometric gate on the present. -/
def perm (W : ValuedEnvironment ι) (R : Reg ι) (f : ∀ i, Equiv.Perm (R i)) : Gate W R where
  matrix i := ⟨(f i).pmat ℂ, (f i).symm.pmat ℂ, Equiv.pmat_mul_symm _, Equiv.pmat_symm_mul _⟩
  bounds := by
    refine ⟨0, .of_forall fun i => ?_, .of_forall fun i => ?_⟩ <;>
      rw [zero_div] <;> exact perm_bound _

variable (D : Gate W R)

/-- The inverse has the same bound. -/
def inverse : Gate W R where
  matrix i := (D.matrix i)⁻¹
  bounds := by
    obtain ⟨c,h,k⟩ := D.bounds
    exact ⟨c,k,h⟩

omit [ValuedLatticeLaws] in
/-- Pointwise inverse in the output order. -/
theorem right (i : ι) : D.mat i * D.inverse.mat i = 1 := (D.matrix i).val_inv

omit [ValuedLatticeLaws] in
/-- Pointwise inverse in the input order. -/
theorem left (i : ι) : D.inverse.mat i * D.mat i = 1 := (D.matrix i).inv_val

/-- Repeat a gate on a passive factor, with the first register untouched. -/
def passive (F : Reg ι) : Gate W (F.prod R) where
  matrix i := {
    val := 1 ⊗ₖ (D.matrix i).val
    inv := 1 ⊗ₖ (D.matrix i).inv
    val_inv := by
      rw [← mul_kronecker_mul, (D.matrix i).val_inv, Matrix.one_mul, one_kronecker_one]
    inv_val := by
      rw [← mul_kronecker_mul, (D.matrix i).inv_val, Matrix.one_mul, one_kronecker_one] }
  bounds := by
    obtain ⟨c,h,k⟩ := D.bounds
    refine ⟨c, h.mono fun i hi => ?_, k.mono fun i ki => ?_⟩
    · simpa only [zero_add] using
        (MatrixHeight.LocalBound.one (κ := F i)).kronecker hi
    · simpa only [zero_add] using
        (MatrixHeight.LocalBound.one (κ := F i)).kronecker ki

omit [ValuedLatticeLaws] in
/-- Matrix of the extension in the ordering of the scanned registers. -/
theorem passive_mat (F : Reg ι) (i : ι) :
    (D.passive F).mat i = 1 ⊗ₖ D.mat i := rfl

end Gate

end
end SectionConjecture.LogBound.ValuedAction
