import SectionConjecture.LogBound.SeedEstimates.FramePlacement
import SectionConjecture.LogBound.SeedEstimates.LeftFrame
import SectionConjecture.LogBound.SeedEstimates.PlanSaturation

/-!
# The moving frame in the table coordinates

For the moving system (M3–M4), the output has a fixed Betti change
to the table index. Absorb it before transfer. The same analytic frame
then shows the specialized flag at zero and the prescribed reading at
each nonzero point of the small disk.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation (Tape push std push_mul)
open Transport OrientationData
open Active.Stage (test)
open ScalarCopy.Labels (columns)
open scoped LaurentSeries

variable {α I : Type} [Fintype I] {Z : FI} {m : ℕ} {W : Set α} {d : Fin m → ℤ}
    {Ψ : α → ℂ → Matrix (Fin m) (Fin m) ℂ} {r C : ℝ}

open scoped Matrix.Norms.Elementwise in
/-- Absorb a fixed, possibly rectangular, change to the output index in
the numbered analytic frame. The radius and the degree order stay fixed. -/
theorem FrameFamilyBounds.to_columns (hΨ : FrameFamilyBounds W d Ψ r C) (e : Fin m ≃ I)
    (T : Matrix Z.α I ℂ) (hT : Function.Bijective T.mulVecLin) :
    ∃ (f : Fin m ≃ Z.α) (L : ℝ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ),
      0 < L ∧ FrameFamilyBounds W d Φ r L ∧
      ∀ y z, push (basisMap ℂ f) (push (Φ y z) (std d)) =
        push T (push (basisMap ℂ e) (push (Ψ y z) (std d))) := by
  have hc : Fintype.card I = Fintype.card Z.α :=
    ((injective_mulVec_iff_rank T).mp hT.1).symm.trans ((surjective_mulVec_iff_rank T).mp hT.2)
  let f : Fin m ≃ Z.α := Fintype.equivOfCardEq ((Fintype.card_congr e).trans hc)
  let A := basisMap ℂ f.symm * (T * basisMap ℂ e)
  have hA : IsUnit A :=
    mulVec_injective_iff_isUnit.mp
      (mbij_mul (mbij_basisMap f.symm) (mbij_mul hT (mbij_basisMap e))).1
  obtain ⟨L, hL, bounds⟩ := hΨ.left_mul (K := max ‖A‖ ‖A⁻¹‖) (fun _ => A)
    (fun _ _ => hA)
    (fun _ _ _ _ => (norm_entry_le_entrywise_sup_norm A).trans (le_max_left _ _))
    (fun _ _ _ _ => (norm_entry_le_entrywise_sup_norm A⁻¹).trans (le_max_right _ _))
  refine ⟨f, L, _, hL, bounds, ?_⟩
  intro y z
  have he : basisMap ℂ f * A = T * basisMap ℂ e := by
    unfold A
    rw [← Matrix.mul_assoc, basisMap_mul_symm, Matrix.one_mul]
  rw [push_mul A, ← push_mul, he, push_mul]

/-- A single frame on the original table column index, at a retained centre
of an ordered plan. Only the punctured family is read away from the centre. -/
theorem AnalyticFrame.of_column_window (hr : 0 < r) (hΨ : FrameFamilyBounds W d Ψ r C)
    (e : Fin m ≃ I) (read : α → ℂ → Tape ℂ I)
    (B : α → Matrix I I ℂ) (Y : α → ModuleFlag ℂ⸨X⸩ I)
    (hread : ∀ y ∈ W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      read y z = push (basisMap ℂ e) (push (Ψ y z) (std d)))
    (hzero : ∀ y ∈ W, push (B y) (Y y).sp = push (basisMap ℂ e) (push (Ψ y 0) (std d)))
    (T : Matrix Z.α I ℂ) (hT : Function.Bijective T.mulVecLin)
    (yc : ℕ → α) (retained : Set ℕ) (hy : ∀ n ∈ retained, yc n ∈ W) :
    letI : Nonempty α := ⟨yc 0⟩
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype (columns Z).E]
      {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ i : ★ℕ, test retained i →
        ∃ A : AnalyticFrame p (columns Z).E,
          A.F 0 = asFlt ℂ (columns Z).E ✧(push (T * B (yc i)) (Y (yc i)).sp) ∧
          ∀ z, z ≠ 0 → InSmallDisc p z →
            A.F z = asFlt ℂ (columns Z).E ✧(push T (read (yc i) z)) := by
  let : Nonempty α := ⟨yc 0⟩
  obtain ⟨f, L, Φ, hL, bounds, eq⟩ := hΨ.to_columns (Z := Z) e T hT
  eventually M =>
  intro _ _ p _ low i hi
  unfold test at hi
  have hyi : ☆(⬡(☆(yc i)) ∈ W) := by
    transfer [hi]
    exact hy _ hi
  obtain ⟨A, _, ha⟩ := ‡(AnalyticFrame.of_columns (Z := Z) f hr hL.le bounds) low ✧(yc i) hyi
  refine ⟨A, ?_, ?_⟩
  · rw [ha 0 (wet_zero p)]
    congr 1
    lin_transfer [hi]
    intros
    rw [eq, push_mul T, hzero _ (hy _ (by assumption))]
  · intro z hz hs
    have pr : p ☆(r⁻¹) := by
      apply low
      · lin_transfer
        exact (inv_pos.2 hr).le
      · exact ‡(limited_fixed r⁻¹)
    have hl := hs (show (0 : ★ℝ) ≤ ☆(r⁻¹) by lin_transfer; exact (inv_pos.2 hr).le) pr
    rw [abv_cnorm] at hl
    unfold cnorm at hl
    rw [ha z hs]
    congr 1
    lin_transfer [hi, hz, hl]
    intros
    rename_i hi' hz' hl'
    rw [mul_inv_lt_iff₀ hr, one_mul] at hl'
    rw [eq, hread _ (hy _ hi') _ hz' hl']

end SectionConjecture.LogBound.SeedEstimates
