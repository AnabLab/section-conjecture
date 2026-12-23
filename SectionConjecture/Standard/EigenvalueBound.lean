import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Series
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import SectionConjecture.Standard.CompactRoots

/-!
# Eigenvalues in the domain of convergence of the logarithm
-/

namespace SectionConjecture.Standard

open OAI.NumberTheory.Transcendence.Arith.Local
open scoped TensorProduct
open CompactRoots

attribute [local instance 2000] Valued.completable

/-- Congruence to the identity puts every eigenvalue in the open unit ball around one. -/
theorem norm_sub_one_lt_of_cong {p : ℕ} [Fact p.Prime] {T : Type*}
    [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.Free ℤ_[p] T]
    {X : Module.End ℤ_[p] T} (hX : Cong (p^2) 1 X)
    {x : ℂ_[p]} (hx : ((X.baseChange ℚ_[p]).charpoly.map (algebraMap ℚ_[p] ℂ_[p])).IsRoot x) :
    ‖x - 1‖ < 1 := by
  let V := ℚ_[p] ⊗[ℤ_[p]] T
  let U := ℂ_[p] ⊗[ℚ_[p]] V
  let φ : Module.End ℤ_[p] T →ₐ[ℤ_[p]] Module.End ℂ_[p] U :=
    ((Module.End.baseChangeHom ℚ_[p] ℂ_[p] V).restrictScalars ℤ_[p]).comp
      (Module.End.baseChangeHom ℤ_[p] ℚ_[p] T)
  have he : (φ X).HasEigenvalue x := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    change ((X.baseChange ℚ_[p]).baseChange ℂ_[p]).charpoly.IsRoot x
    rwa [LinearMap.charpoly_baseChange]
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  obtain ⟨Z,hZ⟩ := hX
  have hp : (p : ℂ_[p])^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr
    (Fact.out : Nat.Prime p).ne_zero)
  let y := (x - 1) / (p : ℂ_[p])^2
  have hvY : (φ Z).HasEigenvector y v := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv.2⟩
    have H := Module.End.mem_eigenspace_iff.mp hv.1
    rw [hZ, map_add, map_one, map_nsmul, LinearMap.add_apply, Module.End.one_apply,
      LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ_[p], Nat.cast_pow] at H
    apply smul_right_injective U hp
    dsimp only
    rw [smul_smul, show (p : ℂ_[p])^2 * y = x - 1 from mul_div_cancel₀ _ hp,
        sub_smul, one_smul, ← H, add_sub_cancel_left]
  have hi : IsIntegral ℤ_[p] y := by
    obtain ⟨P, hm, hP⟩ := (IsIntegral.of_finite ℤ_[p] Z).map φ
    have hP' : Polynomial.aeval (φ Z) (P.map (algebraMap ℤ_[p] ℂ_[p])) = 0 := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, hP]
    have h := Module.End.aeval_apply_of_hasEigenvector (p := P.map (algebraMap ℤ_[p] ℂ_[p])) hvY
    rw [hP', LinearMap.zero_apply] at h
    refine ⟨P, hm, ?_⟩
    rw [← Polynomial.eval_map]
    exact (smul_eq_zero.mp h.symm).resolve_right hvY.2
  have hy : ‖y‖ ≤ 1 := (isIntegral_zp_iff p ℂ_[p] hi.tower_top.isAlgebraic).mp hi
  rw [← show (p : ℂ_[p])^2 * y = x - 1 from mul_div_cancel₀ _ hp, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (sq_nonneg _) hy).trans_lt
    (pow_lt_one₀ (norm_nonneg _) (PadicComplex.LogTheory.norm_p_lt_one p ℂ_[p]) (by decide))

end SectionConjecture.Standard
