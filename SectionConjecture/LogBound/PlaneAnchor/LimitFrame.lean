import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# The central quotient in the original Legendre coordinates

The Legendre residue sends e₀ to j = e₁ − b e₀ and kills j.
In the calibrated frame b = 1/3. Write f = (f₀, f₁) for a map out of
the Legendre system. Its coinvariant coordinate is f(j) + R f₀, where
R is the residue of the other factor.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.LimitFrame

open Matrix
open scoped Kronecker
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

variable {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]

/-- Insert a column in the specified coordinate of the two-column Hom. -/
def put (K n : Type*) [CommRing K] [DecidableEq n] (t : Fin 2) : Matrix (n × Fin 2) n K :=
  Matrix.of fun i j => if i.2 = t then (1 : Matrix n n K) i.1 j else 0

theorem mul_put {m : Type*} (M : Matrix m (n × Fin 2) K) (t : Fin 2) (i : m) (j : n) :
    (M * put K n t) i j = M i (j,t) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, put, Matrix.one_apply]

theorem put_mul {m : Type*} (M : Matrix n m K) (t : Fin 2) (i : n) (r : Fin 2) (j : m) :
    (put K n t * M) (i,r) j = if r = t then M i j else 0 := by
  by_cases h : r = t <;> simp [Matrix.mul_apply, put, h, Matrix.one_apply]

@[simp] theorem putT_put (s t : Fin 2) :
    (put K n s)ᵀ * put K n t = if t = s then (1 : Matrix n n K) else 0 := by
  ext i j
  rw [mul_put]
  by_cases h : t = s
  · simp [put, h, Matrix.one_apply, eq_comm]
  · simp [put, h]

theorem put_sum :
    put K n 0 * (put K n 0)ᵀ + put K n 1 * (put K n 1)ᵀ =
      (1 : Matrix (n × Fin 2) (n × Fin 2) K) := by
  ext ⟨i,r⟩ ⟨j,t⟩
  rw [Matrix.add_apply, put_mul, put_mul]
  fin_cases r <;> fin_cases t <;> simp [put, Matrix.one_apply, eq_comm]

variable (R : Matrix n n K) (b : K)

def leg : Matrix (Fin 2) (Fin 2) K := !![-b,-(b*b); 1,b]

/-- Residue of Hom in tensor indices. -/
def res : Matrix (n × Fin 2) (n × Fin 2) K :=
  R ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K) - (1 : Matrix n n K) ⊗ₖ (leg b)ᵀ

/-- Quotient over the whole time-zero face. -/
def project : Matrix n (n × Fin 2) K :=
  (put K n 1)ᵀ + (R - b • 1) * (put K n 0)ᵀ

@[simp] theorem project_put_one : project R b * put K n 1 = 1 := by
  simp [project, Matrix.add_mul, Matrix.mul_assoc]

@[simp] theorem project_put_zero : project R b * put K n 0 = R - b • 1 := by
  simp [project, Matrix.add_mul, Matrix.mul_assoc]

theorem res_put_one :
    res R b * put K n 1 = put K n 1 * (R - b • 1) - put K n 0 := by
  ext ⟨i,r⟩ j
  rw [mul_put, Matrix.sub_apply, put_mul]
  fin_cases r <;> simp [res, leg, put, mul_comm]

theorem res_put_zero :
    res R b * put K n 0 = put K n 0 * (R + b • 1) + put K n 1 * ((b*b) • (1 : Matrix n n K)) := by
  ext ⟨i,r⟩ j
  rw [mul_put, Matrix.add_apply, put_mul, put_mul]
  fin_cases r <;> simp [res, leg, mul_comm]

/-- Explicit contraction of the two-column complex, over the ground ring. -/
theorem section_project :
    put K n 1 * project R b =
      1 + res R b * put K n 1 * (put K n 0)ᵀ := by
  rw [res_put_one, Matrix.sub_mul]
  unfold project
  rw [Matrix.mul_add, ← Matrix.mul_assoc]
  conv_rhs => lhs; rw [← put_sum]
  abel

theorem project_res (hs : R * R = 0) : project R b * res R b = 0 := by
  have h (r : Fin 2) : project R b * res R b * put K n r = 0 := by
    fin_cases r
    · change project R b * res R b * put K n 0 = 0
      rw [Matrix.mul_assoc, res_put_zero, Matrix.mul_add, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, project_put_one, project_put_zero, Matrix.one_mul]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hs,
        Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
      abel
    · change project R b * res R b * put K n 1 = 0
      rw [Matrix.mul_assoc, res_put_one, Matrix.mul_sub, ← Matrix.mul_assoc,
        project_put_one, project_put_zero, Matrix.one_mul, sub_self]
  ext i ⟨j,r⟩
  rw [← mul_put (project R b * res R b) r i j, h]
  rfl

theorem project_exact (hs : R * R = 0) :
    LinearMap.ker (project R b).mulVecLin = LinearMap.range (res R b).mulVecLin := by
  ext x
  constructor
  · intro h
    change project R b *ᵥ x = 0 at h
    have eq := congrArg (fun M => M *ᵥ x) (section_project R b)
    rw [← mulVec_mulVec, h, mulVec_zero, add_mulVec, one_mulVec] at eq
    refine ⟨-(put K n 1 *ᵥ (put K n 0)ᵀ *ᵥ x), ?_⟩
    rw [mulVecLin_apply, mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    exact (eq_neg_of_add_eq_zero_left eq.symm).symm
  · rintro ⟨y,rfl⟩
    change project R b *ᵥ res R b *ᵥ y = 0
    rw [mulVec_mulVec, project_res R b hs, zero_mulVec]

theorem factor {m : Type*} (V : Matrix m (n × Fin 2) K) (hv : V * res R b = 0) :
    V * put K n 1 * project R b = V := by
  rw [Matrix.mul_assoc, section_project, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hv, Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- At the face U is the untwisted Hom comparison. The projected matrix
is invertible and realizes exactly the split de Rham quotient. -/
theorem period (q : Matrix n (n × Fin 2) K) (i : Matrix (n × Fin 2) n K) (qi : q * i = 1)
    (U : (Matrix (n × Fin 2) (n × Fin 2) K)ˣ) (h : q * U.val * res R b = 0) :
    ∃ P : (Matrix n n K)ˣ, P.val = q * U.val * put K n 1 ∧
      P.inv = project R b * U.inv * i ∧ q * U.val = P.val * project R b := by
  have fac := factor R b (q * U.val) h
  have hright : q * U.val * put K n 1 * (project R b * U.inv * i) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fac, Matrix.mul_assoc q, U.val_inv,
      Matrix.mul_one, qi]
  exact ⟨⟨_, _, hright, mul_eq_one_comm.mp hright⟩, rfl, rfl, fac.symm⟩

omit [Fintype n] in
theorem map_put {S : Type*} [CommRing S] (σ : K →+* S) (t : Fin 2) :
    (put K n t).map σ = put S n t := by
  ext i j
  simp [put, one_apply, apply_ite σ]

theorem map_project {S : Type*} [CommRing S] (σ : K →+* S) :
    (project R b).map σ = project (R.map σ) (σ b) := by
  rw [project, Matrix.map_add σ (map_add σ), Matrix.map_mul]
  have h : (R - b • (1 : Matrix n n K)).map σ = R.map σ - σ b • (1 : Matrix n n S) := by
    ext i j
    simp [one_apply, apply_ite σ]
  have tr (t : Fin 2) : (put K n t)ᵀ.map σ = (put S n t)ᵀ :=
    congrArg Matrix.transpose (map_put σ t)
  rw [h, tr, tr, project]

section Flag

variable {F : Type*} [Field F]

/-- Standard grades for a Hom with Legendre grades 1,0. -/
def grades (d : n → ℤ) (i : n × Fin 2) := d i.1 - if i.2 = 0 then 1 else 0

theorem project_std (D : Matrix n n F) (c : F) (d : n → ℤ)
    (hd : ∀ j, 0 ≤ d j ∧ d j ≤ 1) :
    push (project D c) (std (grades d)) = std d := by
  funext p
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine mem_std.mpr ?_
    intro i hi
    have hp : 0 < p := lt_of_le_of_lt (hd i).1 hi
    have hz : (put F n 0)ᵀ *ᵥ x = 0 := by
      ext j
      have he : x (j,0) = 0 := mem_std.mp hx (j,0) (by
        simp only [grades, ↓reduceIte]
        have := (hd j).2
        omega)
      simp [mulVec, dotProduct, Fintype.sum_prod_type, put, Matrix.one_apply, he]
    have he : x (i,1) = 0 := mem_std.mp hx (i,1) (by simpa [grades] using hi)
    rw [mulVecLin_apply, project, add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, add_zero]
    simp [mulVec, dotProduct, Fintype.sum_prod_type, put, Matrix.one_apply, he]
  · intro x hx
    refine ⟨put F n 1 *ᵥ x, mem_std.mpr ?_, ?_⟩
    · rintro ⟨i,t⟩ hi
      by_cases ht : t = 1
      · subst t
        have he := mem_std.mp hx i (by simpa [grades] using hi)
        simp [mulVec, dotProduct, put, Matrix.one_apply, he]
      · simp [mulVec, dotProduct, put, ht]
    · rw [mulVecLin_apply, mulVec_mulVec, project_put_one, one_mulVec]

/-- The comparison used for the quotient kills the residue once the
rational projection kills the turn logarithm. -/
theorem kills {m : Type*} (D : Matrix n n F) (c : F)
    {q : Matrix m (n × Fin 2) F} {N U : Matrix (n × Fin 2) (n × Fin 2) F}
    {t : F} (ht : t ≠ 0) (hq : q * N = 0) (hu : N * U = t • (U * res D c)) :
    q * U * res D c = 0 := by
  have e : t • (q * U * res D c) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_smul, ← hu, ← Matrix.mul_assoc, hq, Matrix.zero_mul]
  exact (smul_eq_zero.mp e).resolve_left ht

end Flag

end SectionConjecture.LogBound.PlaneAnchor.LimitFrame
