import SectionConjecture.LogBound.SeedEstimates.SaturatedCentre
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor
import OAI.AlgebraicGeometry.ZilberPink.Availability.StandardRange
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Coordinates

/-!
# The analytic frame on the actual column index

Transfer the ordered family after restoring the original column labels.
The flag on the whole small disk is the externalization of the original
reading, for the same degree labels at the centre and on the rim.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps
open Transport OrientationData
open ScalarCopy.Labels (columns)
open scoped Matrix.Norms.Frobenius

variable {α : Type} {Z : FI} {m : ℕ} {W : Set α} {d : Fin m → ℤ}
    {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ} {r C : ℝ}

private theorem placed_flag (e : Fin m ≃ Z.α) (d : Fin m → ℤ)
    (B : Matrix (Fin m) (Fin m) ℂ) :
    push (B.submatrix e.symm e.symm) (std (d ∘ e.symm)) =
      push (basisMap ℂ e) (push B (std d)) := by
  have ht : push (basisMap ℂ e) (std d) = std (d ∘ e.symm) :=
    FlagGeneration.FilteredComparison.std_reindex d e
  have he : B.submatrix e.symm e.symm * basisMap ℂ e = basisMap ℂ e * B := by
    rw [mul_basisMap, basisMap_mul]
    ext i j
    simp
  rw [← ht, ← push_mul, he, push_mul]

private theorem placed_omega (e : Fin m ≃ Z.α) (h : FrameFamilyBounds W d Φ r C)
    {y : α} (hy : y ∈ W) {s : ℂ} (hs : ‖s‖ < r) :
    LowEnergy.omega (fun z => (Φ y z).submatrix e.symm e.symm) s =
      ((Φ y s)⁻¹ * entryDeriv (Φ y) s).submatrix e.symm e.symm := by
  have hu : AnalyticAt ℂ (fun z => (Φ y z).submatrix e.symm e.symm) s :=
    walked fun _ _ => h.analyticAt hy hs _ _
  unfold LowEnergy.omega
  rw [inv_submatrix_equiv, ← submatrix_mul_equiv _ _ _ e.symm _]
  congr 1
  ext i j
  exact (tread hu i j).symm

/-- The uniform bounds in numbered coordinates produce an analytic frame on the
actual column index. They give the restored flag at every point of the disk. -/
theorem AnalyticFrame.of_columns (e : Fin m ≃ Z.α) (hr : 0 < r) (hC : 0 ≤ C)
    (h : FrameFamilyBounds W d Φ r C) :
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype (columns Z).E] {p : ★ℝ → Prop} [Alcove p],
      BoundLE Limited p → ∀ y : ★α, ☆(y ∈ W) →
        ∃ A : AnalyticFrame p (columns Z).E,
          (fun a => (A.d a : ★ℤ)) = asVec ℤ (columns Z).E ✧(d ∘ e.symm) ∧
          ∀ z, InSmallDisc p z →
            A.F z = asFlt ℂ (columns Z).E ✧(push (basisMap ℂ e) (push (Φ y z) (std d))) := by
  let U := fun y z => (Φ y z).submatrix e.symm e.symm
  obtain ⟨n, hn⟩ := inScale_some (d ∘ e.symm)
  have hu : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r → IsUnit (U y s) := fun y hy s hs =>
    (isUnit_submatrix_equiv _ _).2 (h y hy s hs).2.1
  have hv : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r → ∀ i j, ‖(U y s)⁻¹ i j‖ ≤ C := by
    intro y hy s hs i j
    unfold U
    rw [inv_submatrix_equiv]
    exact (h y hy s hs).2.2.2.1 _ _
  have hw : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r → ∀ i j,
      ‖LowEnergy.omega (U y) s i j‖ ≤ C ∧
      ((d ∘ e.symm) i < (d ∘ e.symm) j - 1 → LowEnergy.omega (U y) s i j = 0) := by
    intro y hy s hs i j
    unfold U
    rw [placed_omega e h hy hs]
    exact ⟨(h y hy s hs).2.2.2.2.1 _ _, (h y hy s hs).2.2.2.2.2.1 _ _⟩
  eventually M =>
  intro _ _ p _ low y hy
  classical
  let w : iVec ℤ (columns Z).E := ✧(d ∘ e.symm)
  obtain ⟨a, ha⟩ := ‡exists_dots (columns Z).E w (‡(standard_fixed n))
    (by unfold w; transfer; exact hn)
  have pC : p ☆C := by
    apply low
    · lin_transfer
      exact hC
    · exact ‡(limited_fixed C)
  have disc {z : ★ℂ} (hz : InSmallDisc p z) : ☆(‖z‖ < r) := by
    have pr : p ☆(r⁻¹) := by
      apply low
      · lin_transfer
        exact (inv_pos.2 hr).le
      · exact ‡(limited_fixed r⁻¹)
    have h' := hz (show (0 : ★ℝ) ≤ ☆(r⁻¹) by lin_transfer; exact (inv_pos.2 hr).le) pr
    rw [abv_cnorm] at h'
    unfold cnorm at h'
    lin_transfer [h']
    intros
    rename_i h''
    rwa [mul_inv_lt_iff₀ hr, one_mul] at h''
  let f : GermSequence (columns Z).E := ✧(U y)
  have unit {z : ★ℂ} (hz : InSmallDisc p z) : IsUnit (stroll f z) := by
    have hs := disc hz
    unfold stroll f
    lin_transfer [hy, hs]
    intros
    exact hu _ (by assumption) _ (by assumption)
  let G : ★ℂ → GL (columns Z).E (★ℂ) := fun z =>
    if hz : InSmallDisc p z then (unit hz).unit else 1
  have hG {z} (hz : InSmallDisc p z) : (G z).val = stroll f z := by
    rw [show G z = (unit hz).unit from dite_eq_left hz]
    exact (unit hz).unit_spec
  refine ⟨⟨a, f, G, fun z => framed (G z).val a, fun {z} hz => ?_, fun {z} hz => (hG hz).symm,
    fun {z} hz => ?_, fun {z} hz => ?_, fun {z} hz => ⟨Units.isUnit _, rfl⟩,
    fun {z} hz => ?_, fun {q} _ _ {z} hz b => ?_⟩, ha, fun z hz => ?_⟩
  · have hs := disc hz
    unfold Walks f
    lin_transfer [hy, hs]
    intros
    exact walked fun _ _ => h.analyticAt (by assumption) (by assumption) _ _
  · intro i j hij
    have hij' : asVec ℤ (columns Z).E w i < asVec ℤ (columns Z).E w j - 1 := by
      rw [← ha]
      dsimp only
      have hij'' : a i < a j - 1 := by omega
      exact_mod_cast hij''
    have hs := disc hz
    unfold tempo f
    rw [asMat_apply]
    rw [asVec_apply, asVec_apply] at hij'
    unfold w at hij'
    lin_transfer [hy, hs, hij']
    intros
    exact (hw _ (by assumption) _ (by assumption) _ _).2 (by assumption)
  · intro i j
    have hs := disc hz
    refine Holds.of_le pC ?_
    rw [abv_cnorm]
    unfold cnorm tempo f
    rw [asMat_apply]
    lin_transfer [hy, hs]
    intros
    exact (hw _ (by assumption) _ (by assumption) _ _).1
  · have hs := disc hz
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [hG hz]
      refine Holds.of_le pC ?_
      rw [abv_cnorm]
      unfold cnorm stroll f
      rw [asMat_apply]
      lin_transfer [hy, hs]
      intros
      exact (h _ (by assumption) _ (by assumption)).2.2.1 _ _
    · rw [Matrix.coe_units_inv, hG hz]
      refine Holds.of_le pC ?_
      rw [abv_cnorm]
      unfold cnorm stroll f
      lin_transfer [hy, hs]
      intros
      exact hv _ (by assumption) _ (by assumption) _ _
  · have hs := disc hz
    intro i j
    rw [hG hz, hG (wet_zero p), Matrix.sub_apply]
    have hp : Holds p (☆C : ★ℝ) := by
      rw [holds_self, abs_of_nonneg (by lin_transfer; exact hC)]
      exact pC
    have hq : Holds q (cnorm z) := by
      rw [holds_self, abs_of_nonneg (ComplexAPI.cnorm_nonneg z)]
      exact b
    have hpq := Holds.mul' hp hq
    rw [holds_self, abs_of_nonneg (mul_nonneg (by lin_transfer; exact hC)
      (ComplexAPI.cnorm_nonneg z))] at hpq
    refine Holds.of_le hpq ?_
    rw [abv_cnorm]
    unfold cnorm stroll f
    rw [asMat_apply, asMat_apply]
    lin_transfer [hy, hs]
    intros
    exact (h _ (by assumption) _ (by assumption)).2.2.2.2.2.2 _ _
  · change push (G z).val (std a) = _
    rw [hG hz, ‡(asFlt_std ℂ) (columns Z).E a _ ha]
    unfold stroll
    rw [‡(asFlt_push ℂ)]
    congr 1
    unfold f w
    lin_transfer
    exact placed_flag e d _

/-- Place the numbered frame of `of_family_flag` in table coordinates. The same
change of basis identifies the moving flags throughout the disk. -/
theorem AnalyticFrame.place (e : Fin m ≃ Z.α) (hr : 0 < r) (hC : 0 ≤ C)
    (h : FrameFamilyBounds W d Φ r C) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [Fintype (columns Z).E]
      {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p → ∀ y : ★α, ☆(y ∈ W) →
      ∀ A : AnalyticFrame p (Fin m),
        (∀ z, InSmallDisc p z → A.F z = asFlt ℂ (Fin m)
          ✧(push (⬡(famGerm Φ y) z) (std fun j => natDegrees d (Fin.val j)))) →
        ∃ A' : AnalyticFrame p (columns Z).E,
          (fun a => (A'.d a : ★ℤ)) = asVec ℤ (columns Z).E ✧(d ∘ e.symm) ∧
          ∀ z, InSmallDisc p z → A'.F z =
            push (asMat ℂ (columns Z).E (Fin m) (tableChange (Z := Z) (basisMap ℂ e))) (A.F z) := by
  eventually M =>
  intro _ _ _ p _ low y hy A ha
  obtain ⟨A', hdeg, hf⟩ := ‡(AnalyticFrame.of_columns e hr hC h) low y hy
  refine ⟨A', hdeg, fun z hz => ?_⟩
  rw [ha z hz, ‡(tableChange_push (Z := Z) (basisMap ℂ e) d Φ), hf z hz]

end SectionConjecture.LogBound.SeedEstimates
