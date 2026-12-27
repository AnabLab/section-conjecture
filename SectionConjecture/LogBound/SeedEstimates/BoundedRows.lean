import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Uniform integral row representatives for bounded nonzero determinant
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open Matrix

/-- Matrices congruent modulo their common nonzero determinant admit an integral row change. -/
private theorem bounded_rows_exists_left_mul (I : Type) [Fintype I] [DecidableEq I]
    (A N : Matrix I I ℤ) (hA : A.det ≠ 0) (hdet : N.det = A.det)
    (hdiv : ∀ i j, A.det ∣ N i j - A i j) : ∃ g : GL I ℤ, g.val * A = N := by
  classical
  choose b hb using hdiv
  let B : Matrix I I ℤ := b
  have hN : A + A.det • B = N := by
    ext i j
    change A i j + A.det * B i j = N i j
    rw [← hb i j]
    omega
  let U : Matrix I I ℤ := 1 + B * adjugate A
  have hUA : U * A = N := by
    dsimp [U]
    rw [add_mul, one_mul, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, mul_one, hN]
  have hU : U.det = 1 := by
    apply mul_right_cancel₀ hA
    rw [← det_mul, hUA, hdet, one_mul]
  exact ⟨GeneralLinearGroup.mk'' U (hU.symm ▸ isUnit_one), hUA⟩

/-- For each fixed rank the determinant bound gives an entry bound after
an integral change on the left alone. The determinant can be kept exactly. -/
theorem bounded_rows (I : Type) [Fintype I] [DecidableEq I] (D : ℕ) :
    ∃ d : ℕ, ∀ A : Matrix I I ℤ, A.det ≠ 0 → A.det.natAbs ≤ D →
      ∃ g : GL I ℤ, (g.val * A).det = A.det ∧ ∀ i j, ((g.val * A) i j).natAbs ≤ d := by
  classical
  have hfac : (0 : ℤ) < D.factorial := by exact_mod_cast Nat.factorial_pos D
  let S := {A : Matrix I I ℤ // A.det ≠ 0 ∧ A.det.natAbs ≤ D}
  let R := Set.Icc (-(D : ℤ)) D × Matrix I I (Set.Ico (0 : ℤ) D.factorial)
  let key : S → R := fun A ↦
    (⟨A.val.det, by have := A.property.2; constructor <;> omega⟩,
      fun i j ↦ ⟨A.val i j % D.factorial,
        Int.emod_nonneg _ (ne_of_gt hfac), Int.emod_lt_of_pos _ hfac⟩)
  let rep : Set.range key → S := fun r ↦ Classical.choose r.property
  have hrep (r : Set.range key) : key (rep r) = r.val := Classical.choose_spec r.property
  let d := Finset.univ.sup fun r : Set.range key ↦
    Finset.univ.sup fun i : I ↦ Finset.univ.sup fun j : I ↦ ((rep r).val i j).natAbs
  refine ⟨d, ?_⟩
  intro A hA hD
  let a : S := ⟨A, hA, hD⟩
  let r : Set.range key := ⟨key a, a, rfl⟩
  let N := (rep r).val
  have hkey : key (rep r) = key a := hrep r
  have hdet : N.det = A.det := congrArg (fun x : R ↦ x.1.val) hkey
  have hmod (i j : I) : A i j ≡ N i j [ZMOD (D.factorial : ℤ)] := by
    exact (congrArg (fun x : R ↦ (x.2 i j).val) hkey).symm
  have hdiv : A.det ∣ (D.factorial : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs]
    simpa using Nat.dvd_factorial (Int.natAbs_pos.mpr hA) hD
  obtain ⟨g, hg⟩ := bounded_rows_exists_left_mul I A N hA hdet
    (fun i j ↦ hdiv.trans (hmod i j).dvd)
  refine ⟨g, by rw [hg, hdet], ?_⟩
  intro i j
  rw [hg]
  apply Finset.le_sup_of_le (Finset.mem_univ r)
  apply Finset.le_sup_of_le (Finset.mem_univ i)
  apply Finset.le_sup_of_le (Finset.mem_univ j)
  exact le_rfl

end SectionConjecture.LogBound.SeedEstimates
