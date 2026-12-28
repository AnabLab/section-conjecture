import SectionConjecture.LogBound.SeedEstimates.Puncture
import SectionConjecture.LogBound.SeedEstimates.LaurentRank
import SectionConjecture.LogBound.SeedCategory.PivotKernel
import OAI.NumberTheory.Transcendence.Shared.Rank
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# A common span and the specialized step of a frame

Part 4 of #2721, trmark 95–161 and the Addendum, Proposition `prop:moving` (M3).
Common columns of one Laurent step and an analytic frame, invertible at zero, have the same
span on a punctured disk. The rank comparison of `eventually_rank_laurentMatrix` carries this
to the Laurent field, where the step is framed by the Taylor matrix of the frame. That matrix
is invertible over power series, so `ModuleFlag.sp_framed` specializes the step at zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape push std)
open Filter Topology
open scoped LaurentSeries
open scoped PowerSeries

/-- Columns of degree at least `j`, the others replaced by zero. -/
private theorem range_selected {I K : Type} [Fintype I] [Field K] (Q : Matrix I I K)
    (d : I → ℤ) (j : ℤ) :
    LinearMap.range (Matrix.of fun a b => if j ≤ d b then Q a b else 0).mulVecLin =
      (std d j).map Q.mulVecLin := by
  classical
  let δ : I → K := fun b => if j ≤ d b then 1 else 0
  have hQ : (Matrix.of fun a b => if j ≤ d b then Q a b else 0) = Q * Matrix.diagonal δ := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_diagonal]
    by_cases h : j ≤ d b <;> simp [δ, h]
  have hD : LinearMap.range (Matrix.diagonal δ).mulVecLin = std d j := by
    ext v
    change _ ↔ v ∈ Submodule.pi {i | d i < j} ⊥
    rw [Submodule.mem_pi]
    constructor
    · rintro ⟨x, rfl⟩ b hb
      have hb' : d b < j := hb
      change (Matrix.diagonal δ *ᵥ x) b ∈ (⊥ : Submodule K K)
      rw [Matrix.mulVec_diagonal, Submodule.mem_bot]
      simp [δ, not_le.mpr hb']
    · intro hv
      refine ⟨v, funext fun b => ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
      by_cases h : j ≤ d b
      · simp [δ, h]
      · have hb : v b = 0 := (Submodule.mem_bot K).mp (hv b (not_le.mp h))
        simp [δ, h, hb]
  rw [hQ, Matrix.mulVecLin_mul, LinearMap.range_comp, hD]

/-- Identify the specialized step of the actual frame. -/
theorem CommonColumns.step :
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (L : GL I ℂ) (Y : ModuleFlag ℂ⸨X⸩ I) (G : ℂ → Tape ℂ I) (j : ℤ),
    CommonColumns L Y G j →
    ∀ (e : J ≃ I) (d : J → ℤ) (Ψ : ℂ → Matrix J J ℂ),
    (∀ a b, AnalyticAt ℂ (fun z => Ψ z a b) 0) → IsUnit (Ψ 0) →
    (∀ᶠ z in 𝓝[≠] (0 : ℂ),
      G z j = push (MatrixApprox.basisMap ℂ e) (push (Ψ z) (std d)) j) →
    push L.val Y.sp j = push (MatrixApprox.basisMap ℂ e) (push (Ψ 0) (std d)) j := by
  intro I J _ _ _ _ L Y G j hC e d Ψ hΨ hu hG
  obtain ⟨J', _, A, hA, hAG, hY⟩ := hC
  let d' : I → ℤ := d ∘ e.symm
  let Φ : ℂ → Matrix I I ℂ := fun z => (Ψ z).submatrix e.symm e.symm
  let N : ℂ → Matrix I I ℂ := fun z => L⁻¹.val * Φ z
  let M1 : ℂ → Matrix I J' ℂ := fun z => L⁻¹.val * A z
  let M2 : ℂ → Matrix I I ℂ := fun z => Matrix.of fun a b => if j ≤ d' b then N z a b else 0
  -- The frame, reindexed by `e`, in the coordinates of `I`.
  have hpush (z : ℂ) : push (MatrixApprox.basisMap ℂ e) (push (Ψ z) (std d)) j =
      (std d' j).map (Φ z).mulVecLin := by
    have hb (w : J → ℂ) : MatrixApprox.basisMap ℂ e *ᵥ w = w ∘ e.symm := by
      funext i
      simp only [Matrix.mulVec, dotProduct, MatrixApprox.basisMap_apply, ite_mul, one_mul,
        zero_mul, ← Equiv.symm_apply_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Function.comp_apply]
    have hΦ (x : J → ℂ) : Φ z *ᵥ (x ∘ e.symm) = (Ψ z *ᵥ x) ∘ e.symm := by
      rw [Matrix.submatrix_mulVec_equiv]
      simp [Function.comp_def]
    ext v
    change v ∈ ((Submodule.pi {b | d b < j} ⊥).map (Ψ z).mulVecLin).map
      (MatrixApprox.basisMap ℂ e).mulVecLin ↔ v ∈ (Submodule.pi {b | d' b < j} ⊥).map _
    simp only [Submodule.mem_map, Submodule.mem_pi, Matrix.mulVecLin_apply,
      Set.mem_ofPred_eq, hb]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x ∘ e.symm, fun b hb => hx _ hb, hΦ x⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨_, ⟨y ∘ e, fun b hb => ?_, rfl⟩, ?_⟩
      · simpa [d'] using hy (e b) (by simpa [d'] using hb)
      · rw [← hΦ]
        simp [Function.comp_def]
  have hana {n : Type} [Fintype n] (B : ℂ → Matrix I n ℂ)
      (hB : ∀ a b, AnalyticAt ℂ (fun z => B z a b) 0) (C : Matrix I I ℂ) :
      ∀ a b, AnalyticAt ℂ (fun z => (C * B z) a b) 0 := by
    intro a b
    simp only [Matrix.mul_apply]
    exact Finset.univ.analyticAt_fun_sum fun c _ => analyticAt_const.mul (hB c b)
  have hΦa : ∀ a b, AnalyticAt ℂ (fun z => Φ z a b) 0 := fun a b => hΨ (e.symm a) (e.symm b)
  have hNa : ∀ a b, AnalyticAt ℂ (fun z => N z a b) 0 := hana Φ hΦa _
  have hM1 : ∀ a b, AnalyticAt ℂ (fun z => M1 z a b) 0 := hana A hA _
  have hM2 : ∀ a b, AnalyticAt ℂ (fun z => M2 z a b) 0 := by
    intro a b
    by_cases h : j ≤ d' b
    · simpa [M2, h] using hNa a b
    · simpa [M2, h] using analyticAt_const
  have hcat {n p : Type} [Fintype n] [Fintype p] (B : ℂ → Matrix I n ℂ) (C : ℂ → Matrix I p ℂ)
      (hB : ∀ a b, AnalyticAt ℂ (fun z => B z a b) 0)
      (hC : ∀ a b, AnalyticAt ℂ (fun z => C z a b) 0) :
      (∀ a b, AnalyticAt ℂ (fun z => Matrix.fromCols (B z) (C z) a b) 0) ∧
        laurentMatrix (fun z => Matrix.fromCols (B z) (C z)) =
          Matrix.fromCols (laurentMatrix B) (laurentMatrix C) := by
    refine ⟨fun a b => ?_, Matrix.ext fun a b => ?_⟩
    · cases b with
      | inl b => exact hB a b
      | inr b => exact hC a b
    · cases b <;> rfl
  -- Near zero the two spans agree.
  have hnear : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      LinearMap.range (M1 z).mulVecLin = LinearMap.range (M2 z).mulVecLin := by
    filter_upwards [hAG, hG] with z h1 h2
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, ← h1, h2, hpush, range_selected,
      ← Submodule.map_comp, ← Matrix.mulVecLin_mul]
  obtain ⟨z, hz, r1, r2, r12, r21⟩ := (hnear.and
    ((eventually_rank_laurentMatrix M1 hM1).and ((eventually_rank_laurentMatrix M2 hM2).and
      ((eventually_rank_laurentMatrix _ (hcat M1 M2 hM1 hM2).1).and
        (eventually_rank_laurentMatrix _ (hcat M2 M1 hM2 hM1).1))))).exists
  rw [(hcat M1 M2 hM1 hM2).2] at r12
  rw [(hcat M2 M1 hM2 hM1).2] at r21
  have hT : LinearMap.range (laurentMatrix M1).mulVecLin =
      LinearMap.range (laurentMatrix M2).mulVecLin := by
    apply le_antisymm
    · rw [Matrix.range_le_iff_rank, ← r12, ← r2]
      exact (Matrix.range_le_iff_rank _ _).mp hz.le
    · rw [Matrix.range_le_iff_rank, ← r21, ← r1]
      exact (Matrix.range_le_iff_rank _ _).mp hz.ge
  -- The Taylor matrix of the frame is invertible over power series.
  let P : Matrix I I ℂ⟦X⟧ := Matrix.of fun a b => taylorSeries 0 (fun z => N z a b)
  have hP0 : P.map PowerSeries.constantCoeff = N 0 :=
    Matrix.ext fun a b => constantCoeff_taylorSeries _ _
  have hPu : IsUnit P := by
    have hN0 : IsUnit (N 0) := by
      refine (Units.isUnit L⁻¹).mul ?_
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self,
        ← Matrix.isUnit_iff_isUnit_det]
      exact hu
    rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
      RingHom.mapMatrix_apply, hP0, ← Matrix.isUnit_iff_isUnit_det]
    exact hN0
  let U : GL I ℂ⟦X⟧ := hPu.unit
  have hYj : Y j = framed (U.val.map (algebraMap _ _)) d' j := by
    have hL2 : laurentMatrix M2 =
        Matrix.of fun a b => if j ≤ d' b then laurentMatrix N a b else 0 := by
      refine Matrix.ext fun a b => ?_
      by_cases h : j ≤ d' b
      · have hf : (fun z => M2 z a b) = fun z => N z a b := funext fun z => by simp [M2, h]
        simp only [Matrix.of_apply, h, ite_true]
        change algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 fun z => M2 z a b) =
          algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 fun z => N z a b)
        rw [hf]
      · simp only [Matrix.of_apply, h, ite_false]
        change algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 fun z => M2 z a b) = 0
        simp [M2, h]
    rw [hY]
    change LinearMap.range (laurentMatrix M1).mulVecLin = _
    rw [hT, hL2, range_selected]
    rfl
  have hsp : Y.sp j = (framed (U.val.map (algebraMap _ _)) d').sp j := by
    unfold ModuleFlag.sp ModuleFlag.integral
    rw [hYj]
  rw [hpush 0]
  change (Y.sp j).map L.val.mulVecLin = _
  rw [hsp, ModuleFlag.sp_framed]
  change ((Submodule.pi {b | d' b < j} ⊥).map (U.val.map PowerSeries.constantCoeff).mulVecLin).map
    L.val.mulVecLin = _
  rw [show U.val = P from rfl, hP0, ← Submodule.map_comp, ← Matrix.mulVecLin_mul,
    ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
