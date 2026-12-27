import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Generalized inverses over the real numbers

In §2, `lemma:real-calculus`, of *The Abelian Zilber–Pink Conjecture* (24 September 2026)
real homomorphisms have generalized inverses in the real homomorphism spaces. We deduce this
from complete reducibility. If every element `x` of a finite `ℤ`-algebra `A` has some `y`
with `x y x = N x`, `N > 0`, then the trace form of `A ⊗ ℚ` is nondegenerate, since the
trace of a nonzero idempotent is its rank. It stays nondegenerate over `ℝ`, so the Jacobson
radical of `A ⊗ ℝ`, whose elements are nilpotent, vanishes and `A ⊗ ℝ` is semisimple.
-/

open scoped TensorProduct

namespace SectionConjecture.Phase2

noncomputable section

section Trace

variable (K : Type*) [Field K] (E : Type*) [Ring E] [Algebra K E]

/-- The trace form `(x, y) ↦ Tr (z ↦ x y z)` of a possibly noncommutative algebra. -/
def mulTraceForm : LinearMap.BilinForm K E :=
  (LinearMap.mul K E).compr₂ ((LinearMap.trace K E) ∘ₗ (LinearMap.mul K E))

@[simp] theorem mulTraceForm_apply (x y : E) :
    mulTraceForm K E x y = LinearMap.trace K E (LinearMap.mulLeft K (x * y)) := rfl

variable {K E}

/-- The trace form of a von Neumann regular algebra in characteristic zero is nondegenerate. -/
theorem eq_zero_of_mulTraceForm [CharZero K] [FiniteDimensional K E]
    (h : ∀ x : E, ∃ y, x * y * x = x) {x : E} (hx : ∀ y, mulTraceForm K E x y = 0) : x = 0 := by
  obtain ⟨y, hy⟩ := h x
  have he : IsIdempotentElem (LinearMap.mulLeft K (x * y)) := by
    change LinearMap.mulLeft K (x * y) * LinearMap.mulLeft K (x * y) = _
    ext z
    change x * y * (x * y * z) = x * y * z
    rw [← mul_assoc, ← mul_assoc, hy]
  have h0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero he (hx y)
  have h1 : x * y * x = 0 := LinearMap.congr_fun h0 x
  rw [← hy, h1]

/-- An element of the Jacobson radical of a finite-dimensional algebra is orthogonal to the
whole algebra for the trace form. -/
theorem mulTraceForm_eq_zero_of_mem_jacobson [FiniteDimensional K E] {x : E}
    (hx : x ∈ Ring.jacobson E) (y : E) : mulTraceForm K E x y = 0 := by
  have : IsArtinianRing E := IsArtinianRing.of_finite K E
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := E)
  rw [Ideal.jacobson_bot] at hn
  have hxy : x * y ∈ Ring.jacobson E := Ideal.mul_mem_right _ _ hx
  have hz : (x * y) ^ n = 0 := by
    have := Ideal.pow_mem_pow hxy n
    rwa [hn] at this
  have hL : IsNilpotent (LinearMap.mulLeft K (x * y)) :=
    ⟨n, by rw [LinearMap.pow_mulLeft, hz, LinearMap.mulLeft_zero_eq_zero]⟩
  exact (LinearMap.isNilpotent_trace_of_isNilpotent hL).eq_zero

end Trace

/-- A finite-dimensional von Neumann regular algebra in characteristic zero stays semisimple
after extension of the base field. -/
theorem isSemisimpleRing_baseChange_of_regular (K F : Type*) [Field K] [CharZero K] [Field F]
    [Algebra K F] {E : Type*} [Ring E] [Algebra K E] [FiniteDimensional K E]
    (h : ∀ x : E, ∃ y, x * y * x = x) : IsSemisimpleRing (F ⊗[K] E) := by
  classical
  let b := Module.finBasis K E
  let b' := Algebra.TensorProduct.basis F b
  have hmat : LinearMap.BilinForm.toMatrix b' (mulTraceForm F (F ⊗[K] E)) =
      (LinearMap.BilinForm.toMatrix b (mulTraceForm K E)).map (algebraMap K F) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply,
      mulTraceForm_apply, mulTraceForm_apply, ← LinearMap.trace_baseChange]
    congr 1
    refine b'.ext fun l => ?_
    simp [b', mul_assoc]
  have hK : (LinearMap.BilinForm.toMatrix b (mulTraceForm K E)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have hx : b.equivFun.symm v = 0 := by
      refine eq_zero_of_mulTraceForm (K := K) h fun y => ?_
      have hb : ∀ j, mulTraceForm K E (b.equivFun.symm v) (b j) = 0 := fun j => by
        have := congrFun hv0 j
        rw [Module.Basis.equivFun_symm_apply, map_sum, LinearMap.sum_apply]
        simpa [Matrix.vecMul, dotProduct, LinearMap.BilinForm.toMatrix_apply] using this
      have h1 : mulTraceForm K E (b.equivFun.symm v) = 0 := b.ext hb
      rw [h1, LinearMap.zero_apply]
    exact hv (b.equivFun.symm.injective (hx.trans (map_zero _).symm))
  have hF : (LinearMap.BilinForm.toMatrix b' (mulTraceForm F (F ⊗[K] E))).det ≠ 0 := by
    rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).mpr hK
  have : IsArtinianRing (F ⊗[K] E) := IsArtinianRing.of_finite F _
  refine IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (eq_bot_iff.mpr fun x hx => ?_)
  refine (Submodule.mem_bot _).mpr (by_contra fun hne => hF ?_)
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨b'.equivFun x, fun h0 => hne ?_, ?_⟩
  · exact b'.equivFun.injective (h0.trans (map_zero _).symm)
  · ext j
    have h1 := mulTraceForm_eq_zero_of_mem_jacobson (K := F) hx (b' j)
    conv at h1 => rw [← b'.sum_equivFun x]
    rw [map_sum, LinearMap.sum_apply] at h1
    simpa [Matrix.vecMul, dotProduct, LinearMap.BilinForm.toMatrix_apply] using h1

/-- Transfer of semisimplicity from `ℝ ⊗ E`, `E` a `ℚ`-algebra, to an integral form. -/
theorem isSemisimpleRing_real_of_equiv {A E : Type*} [Ring A] [Ring E] [Algebra ℚ E]
    (j : A →+* E) (e : ℝ ⊗[ℤ] A ≃+ ℝ ⊗[ℚ] E) (he : ∀ c a, e (c ⊗ₜ[ℤ] a) = c ⊗ₜ[ℚ] j a)
    [IsSemisimpleRing (ℝ ⊗[ℚ] E)] : IsSemisimpleRing (ℝ ⊗[ℤ] A) := by
  have hmul (x y : ℝ ⊗[ℤ] A) : e (x * y) = e x * e y := by
    induction x using TensorProduct.inductionOn with
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
    | tmul c a =>
      induction y using TensorProduct.inductionOn with
      | zero => rw [mul_zero, map_zero, mul_zero]
      | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
      | tmul c' a' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, he, he, he, Algebra.TensorProduct.tmul_mul_tmul,
          map_mul]
  let e' : ℝ ⊗[ℤ] A ≃+* ℝ ⊗[ℚ] E := { e with map_mul' := hmul }
  exact RingEquiv.isSemisimpleRing e'.symm

/-- If a finite `ℤ`-algebra `A` is von Neumann regular up to positive integers, then `A ⊗ ℝ`
is semisimple. -/
theorem isSemisimpleRing_real_of_regular {A : Type*} [Ring A] [Module.Finite ℤ A]
    (h : ∀ x : A, ∃ (y : A) (N : ℕ), 0 < N ∧ x * y * x = N • x) :
    IsSemisimpleRing (ℝ ⊗[ℤ] A) := by
  let ι : A →ₗ[ℤ] ℚ ⊗[ℤ] A := TensorProduct.mk ℤ ℚ A 1
  have hloc : IsLocalizedModule (nonZeroDivisors ℤ) ι :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ ι).mpr
      (TensorProduct.isBaseChange ℤ A ℚ)
  have hι (r s : A) : ι (r * s) = ι r * ι s := by
    change (1 : ℚ) ⊗ₜ (r * s) = (1 ⊗ₜ r) * (1 ⊗ₜ s)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hreg : ∀ x : ℚ ⊗[ℤ] A, ∃ y, x * y * x = x := by
    intro x
    obtain ⟨⟨r, ⟨c, hc⟩⟩, hx⟩ := hloc.surj x
    replace hx : c • x = ι r := hx
    have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hc)
    obtain ⟨g, N, hN, hrgr⟩ := h r
    have hx' : x = (c : ℚ)⁻¹ • ι r := by
      rw [← hx, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    refine ⟨((c : ℚ) / N) • ι g, ?_⟩
    rw [hx']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [← hι, ← hι, hrgr, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp
  have := isSemisimpleRing_baseChange_of_regular ℚ ℝ hreg
  exact isSemisimpleRing_real_of_equiv
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := A)).toRingHom
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ A).symm.toAddEquiv
    fun _ _ => TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul ..

/-- A semisimple ring is von Neumann regular. -/
theorem exists_mul_mul_eq_of_isSemisimpleRing {E : Type*} [Ring E] [IsSemisimpleRing E] (x : E) :
    ∃ y, x * y * x = x := by
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp
    (show e ∈ Ideal.span {x} from hI ▸ Ideal.mem_span_singleton_self e)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp
    (show x ∈ Ideal.span {e} from hI ▸ Ideal.mem_span_singleton_self x)
  refine ⟨y, ?_⟩
  rw [mul_assoc, hy, ← hz, mul_assoc, he.eq]

end

end SectionConjecture.Phase2
