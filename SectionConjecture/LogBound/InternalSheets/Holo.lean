import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Entrywise holomorphic matrices

Addendum, after Proposition 22.2 (Lemma 22.2): "the entries of (22.3) are sums of boundedly
many products of the leaf gates, the last gates, their inverses, projections, the
permutation `Q` and fixed rational matrices". This file collects the closure properties
that turn that sentence into a proof. Entrywise holomorphy on a set is preserved by
sums, products of (block) matrices and scalar multiples, and it passes from an invertible
matrix to its inverse, through the adjugate and the determinant.
-/

open Matrix

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E}
  {m n o : Type*}

/-- Finite products of holomorphic functions of several variables. -/
theorem differentiableOn_prod {ι : Type*} (s : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) V) :
    DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Every entry of the matrix-valued function is complex differentiable on `V`. -/
def Holo (V : Set E) (f : E → Matrix m n ℂ) : Prop :=
  ∀ a b, DifferentiableOn ℂ (fun z => f z a b) V

namespace Holo

theorem const (M : Matrix m n ℂ) : Holo V fun _ => M :=
  fun _ _ => differentiableOn_const _

theorem zero : Holo V fun _ => (0 : Matrix m n ℂ) := const 0

theorem add {f h : E → Matrix m n ℂ} (hf : Holo V f) (hh : Holo V h) :
    Holo V fun z => f z + h z :=
  fun a b => (hf a b).add (hh a b)

theorem smul {f : E → Matrix m n ℂ} (c : ℂ) (hf : Holo V f) :
    Holo V fun z => c • f z :=
  fun a b => (hf a b).const_mul c

theorem sum {ι : Type*} (s : Finset ι) {f : ι → E → Matrix m n ℂ}
    (hf : ∀ i ∈ s, Holo V (f i)) : Holo V fun z => ∑ i ∈ s, f i z := by
  intro a b
  simp only [Matrix.sum_apply]
  exact DifferentiableOn.fun_sum fun i hi => hf i hi a b

theorem mul [Fintype n] {f : E → Matrix m n ℂ} {h : E → Matrix n o ℂ}
    (hf : Holo V f) (hh : Holo V h) : Holo V fun z => f z * h z := by
  intro a b
  simp only [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ => (hf a k).mul (hh k b)

/-- Only the values on `V` matter. -/
theorem congr {f h : E → Matrix m n ℂ} (hf : Holo V f) (he : ∀ z ∈ V, h z = f z) :
    Holo V h :=
  fun a b => (hf a b).congr fun z hz => by rw [he z hz]

/-- The determinant is a polynomial in the entries. -/
theorem det [Fintype n] [DecidableEq n] {f : E → Matrix n n ℂ} (hf : Holo V f) :
    DifferentiableOn ℂ (fun z => (f z).det) V := by
  simp only [Matrix.det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_prod _ fun i _ => hf (σ i) i).const_mul _

theorem updateRow [DecidableEq m] {f : E → Matrix m n ℂ} (hf : Holo V f) (j : m)
    (c : n → ℂ) : Holo V fun z => (f z).updateRow j c := by
  intro a b
  by_cases h : a = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableOn_const _
  · simp only [Matrix.updateRow_ne h]
    exact hf a b

/-- The adjugate consists of determinants of matrices with one row replaced. -/
theorem adjugate [Fintype n] [DecidableEq n] {f : E → Matrix n n ℂ} (hf : Holo V f) :
    Holo V fun z => (f z).adjugate := by
  intro a b
  simp only [Matrix.adjugate_apply]
  exact (hf.updateRow b (Pi.single a 1)).det

/-- The inverse of a holomorphic invertible matrix is holomorphic: it is the adjugate
divided by the nonvanishing determinant. No hypothesis on the inverse is needed. -/
theorem inv [Fintype n] [DecidableEq n] {U : E → (Matrix n n ℂ)ˣ}
    (hU : Holo V fun z => (U z).val) : Holo V fun z => (U z).inv := by
  have hd (z : E) : (U z).val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (U z).isUnit).ne_zero
  have he (z : E) : (U z).inv = ((U z).val.det)⁻¹ • (U z).val.adjugate := by
    change ((U z)⁻¹ : (Matrix n n ℂ)ˣ).val = _
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  intro a b
  simp only [he, Matrix.smul_apply, smul_eq_mul]
  exact (hU.det.inv fun z _ => hd z).mul (hU.adjugate a b)

end Holo

/-- Entrywise holomorphy of matrices with matrix entries: every block is holomorphic. -/
def BlockHolo {X Y : Type*} (V : Set E) (f : E → Matrix m n (Matrix X Y ℂ)) : Prop :=
  ∀ a b, Holo V fun z => f z a b

namespace BlockHolo

variable {X : Type*} [Fintype X]

/-- Products of block matrices, over the noncommutative ring of square blocks. -/
theorem mul [Fintype n] {f : E → Matrix m n (Matrix X X ℂ)} {h : E → Matrix n o (Matrix X X ℂ)}
    (hf : BlockHolo V f) (hh : BlockHolo V h) : BlockHolo V fun z => f z * h z := by
  intro a b
  simp only [Matrix.mul_apply]
  exact Holo.sum _ fun k _ => (hf a k).mul (hh k b)

end BlockHolo

end
end SectionConjecture.LogBound.InternalSheets
