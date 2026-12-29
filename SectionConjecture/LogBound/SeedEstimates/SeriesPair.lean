import SectionConjecture.LogBound.SeedEstimates.DualSeries
import SectionConjecture.LogBound.SeedEstimates.PairedChange
import SectionConjecture.LogBound.SeedEstimates.NodeInto
import SectionConjecture.LogBound.SeedEstimates.TensorFrame

/-!
# One analytic disc and algebraic frame for the paired leaf

Take the tensor with the dual of the second arm, with the prescribed
numbering of the tensor basis. The two radii can be reduced to a common
one before taking this product.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence
open Matrix PowerSeries
open scoped Kronecker PowerSeries

variable {m n k : ℕ} {α R : Type} [CommRing R]
    {W : Set α} {φ : α → R →+* ℂ}
    {A : Matrix (Fin m) (Fin m) R⟦X⟧} {B : Matrix (Fin n) (Fin n) R⟦X⟧}
    {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ}
    {Ψ : α → ℂ → Matrix (Fin n) (Fin n) ℂ}
    {d : Fin m → ℤ} {e : Fin n → ℤ} {r r' C C' : ℝ}

theorem HasSeriesFrame.tensor (hs : HasSeriesFrame W φ A Φ) (ht : HasSeriesFrame W φ B Ψ)
    (hΦ : ∀ y ∈ W, ∀ i j, AnalyticAt ℂ (fun z => Φ y z i j) 0)
    (hΨ : ∀ y ∈ W, ∀ i j, AnalyticAt ℂ (fun z => Ψ y z i j) 0)
    (t : Fin k ≃ Fin m × Fin n) :
    HasSeriesFrame W φ ((A ⊗ₖ B).submatrix t t)
      (fun y s => (Φ y s ⊗ₖ Ψ y s).submatrix t t) := by
  intro y hy i j
  simp only [submatrix_apply, kroneckerMap_apply]
  refine (taylorSeries_mul (hΦ y hy (t i).1 (t j).1) (hΨ y hy (t i).2 (t j).2)).trans ?_
  rw [hs y hy, ht y hy, _root_.map_mul]

theorem paired_series (hs : HasSeriesFrame W φ A Φ) (ht : HasSeriesFrame W φ B Ψ)
    (hA : IsUnit A) (hB : IsUnit B)
    (hr : 0 < r) (hr' : 0 < r') (hb : FrameFamilyBounds W d Φ r C)
    (hb' : FrameFamilyBounds W e Ψ r' C') (t : Fin k ≃ Fin m × Fin n) :
    IsUnit (pairMatrix t A B) ∧
    HasSeriesFrame W φ (pairMatrix t A B) (fun y s => pairMatrix t (Φ y s) (Ψ y s)) ∧
    ∃ L : ℝ, 0 < L ∧ FrameFamilyBounds W (fun j => d (t j).1 - e (t j).2)
      (fun y s => pairMatrix t (Φ y s) (Ψ y s)) (min r r') L := by
  have hb₀ : FrameFamilyBounds W d Φ (min r r') C :=
    fun _ hy _ hz => hb _ hy _ (lt_of_lt_of_le hz (min_le_left _ _))
  have hb₁ : FrameFamilyBounds W e Ψ (min r r') C' :=
    fun _ hy _ hz => hb' _ hy _ (lt_of_lt_of_le hz (min_le_right _ _))
  have hm : ‖(0 : ℂ)‖ < min r r' := by simpa using lt_min hr hr'
  have hdc := dual_bounds hb₁
  have hu : IsUnit (B.map constantCoeff).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((isUnit_iff_isUnit_det _).mp hB).map _
  have hd := ht.dual hu (fun _ hy => hb₁.analyticAt hy hm)
  refine ⟨pairMatrix_unit t hA hB, hs.tensor hd (fun _ hy => hb₀.analyticAt hy hm)
    (fun _ hy => hdc.analyticAt hy hm) t, ?_⟩
  simpa only [sub_eq_add_neg, Pi.neg_apply, dualFam, pairMatrix] using hb₀.tensor hdc t

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
