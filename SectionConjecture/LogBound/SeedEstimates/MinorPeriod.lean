import SectionConjecture.LogBound.SeedEstimates.MinorData
import SectionConjecture.LogBound.SeedEstimates.PeriodChange

/-! # Transporting the same graded minor to the Betti basis -/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (push push_mul std)

variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {W : Set P} {t : MinorData I J} {G : P → ℂ → ModuleFlag ℂ I} {H : P → ℂ → ModuleFlag ℂ J}

/-- The explicit changed frame is needed to compare the two ends of an arrow. -/
private theorem numbered_period {m : ℕ} (i : Fin m ≃ I) {d : Fin m → ℤ}
    {Φ : P → ℂ → Matrix (Fin m) (Fin m) ℂ} {r C : ℝ}
    (h : FrameFamilyBounds W d Φ r C) (A : P → GL I ℂ)
    (hb : ∃ L : ℝ, ∀ p ∈ W, ∀ i j, ‖(A p).val i j‖ ≤ L ∧ ‖(A p)⁻¹.val i j‖ ≤ L) :
    ∃ L : ℝ, 0 < L ∧ FrameFamilyBounds W d
      (fun p z => (A p).val.submatrix i i * Φ p z) r L ∧
      ∀ p z, push (A p).val (push (basisMap ℂ i) (push (Φ p z) (std d))) =
        push (basisMap ℂ i) (push ((A p).val.submatrix i i * Φ p z) (std d)) := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨L, hL, bounds⟩ := h.left_mul (K := K) (fun p => (A p).val.submatrix i i)
    (fun p _ => (isUnit_submatrix_equiv _ _).mpr (A p).isUnit)
    (fun p hp a b => (hK p hp (i a) (i b)).1)
    (by
      intro p hp a b
      rw [inv_submatrix_equiv, ← coe_units_inv]
      exact (hK p hp (i a) (i b)).2)
  refine ⟨L, hL, bounds, ?_⟩
  intro p z
  have he : (A p).val * basisMap ℂ i = basisMap ℂ i * (A p).val.submatrix i i := by
    rw [mul_basisMap, basisMap_mul]
    ext a b
    simp
  rw [← push_mul, he, push_mul, ← push_mul _ (Φ p z)]

/-- The matrix in the two adapted frames is unchanged by a comparison square. -/
private theorem relative_period {m n : ℕ} (i : Fin m ≃ I) (j : Fin n ≃ J)
    {A : GL I ℂ} {B : GL J ℂ} {f f' : Matrix J I ℂ}
    (h : B.val * f = f' * A.val) (Φ : Matrix (Fin m) (Fin m) ℂ)
    (Ψ : Matrix (Fin n) (Fin n) ℂ) :
    (B.val.submatrix j j * Ψ)⁻¹ * f'.submatrix j i * (A.val.submatrix i i * Φ) =
      Ψ⁻¹ * f.submatrix j i * Φ := by
  have he : f'.submatrix j i * A.val.submatrix i i = B.val.submatrix j j * f.submatrix j i := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv, h]
  have hB : IsUnit (B.val.submatrix j j) := (isUnit_submatrix_equiv _ _).mpr B.isUnit
  rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_assoc _ (f'.submatrix j i), he,
    Matrix.mul_assoc Ψ⁻¹, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hB)]

/-- Period comparison preserves the selected column minor on every punctured disk. -/
theorem MinorData.Onto.period {f f' : P → Matrix J I ℂ} (h : t.Onto W G H f)
    (A : P → GL I ℂ) (B : P → GL J ℂ)
    (hA : ∃ L : ℝ, ∀ p ∈ W, ∀ i j, ‖(A p).val i j‖ ≤ L ∧ ‖(A p)⁻¹.val i j‖ ≤ L)
    (hB : ∃ L : ℝ, ∀ p ∈ W, ∀ i j, ‖(B p).val i j‖ ≤ L ∧ ‖(B p)⁻¹.val i j‖ ≤ L)
    (agree : ∀ p ∈ W, (B p).val * f p = f' p * (A p).val) :
    t.Onto W (fun p z => push (A p).val (G p z)) (fun p z => push (B p).val (H p z)) f' := by
  obtain ⟨r, C, D, c, Φ, Ψ, hr, -, -, hc, hΦ, hΨ, hs⟩ := h
  obtain ⟨L, hL, ha, ea⟩ := numbered_period t.i hΦ A hA
  obtain ⟨K, hK, hb, eb⟩ := numbered_period t.j hΨ B hB
  refine ⟨r, L, K, c, _, _, hr, hL, hK, hc, ha, hb, ?_⟩
  intro p hp z hz hl
  obtain ⟨hG, hH, hm⟩ := hs p hp z hz hl
  refine ⟨(congrArg (push (A p).val) hG).trans (ea p z),
    (congrArg (push (B p).val) hH).trans (eb p z), ?_⟩
  rw [relative_period t.i t.j (agree p hp)]
  exact hm

/-- Period comparison preserves the selected row minor on every punctured disk. -/
theorem MinorData.Into.period {g g' : P → Matrix I J ℂ} (h : t.Into W G H g)
    (A : P → GL I ℂ) (B : P → GL J ℂ)
    (hA : ∃ L : ℝ, ∀ p ∈ W, ∀ i j, ‖(A p).val i j‖ ≤ L ∧ ‖(A p)⁻¹.val i j‖ ≤ L)
    (hB : ∃ L : ℝ, ∀ p ∈ W, ∀ i j, ‖(B p).val i j‖ ≤ L ∧ ‖(B p)⁻¹.val i j‖ ≤ L)
    (agree : ∀ p ∈ W, (A p).val * g p = g' p * (B p).val) :
    t.Into W (fun p z => push (A p).val (G p z)) (fun p z => push (B p).val (H p z)) g' := by
  obtain ⟨r, C, D, c, Φ, Ψ, hr, -, -, hc, hΦ, hΨ, hs⟩ := h
  obtain ⟨L, hL, ha, ea⟩ := numbered_period t.i hΦ A hA
  obtain ⟨K, hK, hb, eb⟩ := numbered_period t.j hΨ B hB
  refine ⟨r, L, K, c, _, _, hr, hL, hK, hc, ha, hb, ?_⟩
  intro p hp z hz hl
  obtain ⟨hG, hH, hm⟩ := hs p hp z hz hl
  refine ⟨(congrArg (push (A p).val) hG).trans (ea p z),
    (congrArg (push (B p).val) hH).trans (eb p z), ?_⟩
  rw [relative_period t.j t.i (agree p hp)]
  exact hm

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
