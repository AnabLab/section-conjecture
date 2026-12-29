import SectionConjecture.LogBound.SeedEstimates.NodeFrame
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames

/-!
# The saturated frame of a sub step, by duality

Addendum, Prop. "The moving system" (M3), and `prop:disks` (D5), for a pullback along a node.
The sub flag `g⁻¹ F` is the dot-product annihilator of the quotient `gᵀ F^⊥` of the dual flag
(OAI's `dualF`, `dual_framed`, `dotPerp_comap`). The dual flag is shown by `Φ⁻ᵀ` with degrees
`-d`, and the uniform bounds pass to it (`dual_bounds`). So `saturate` applies to the dual data,
and `Ψ = Ψ'⁻ᵀ` is the frame of the sub flag.

## Main results

* `dual_bounds`: `FrameFamilyBounds` for `Φ⁻ᵀ` with degrees `-d`.
* `shows_of_dual`: a frame of the dual flag gives a frame of the flag.
* `saturate_into`: the uniformly bounded frame of the sub flag. It is explicit off the centre,
  its flag at the centre is the saturation, and its graded minor (for `SplitMono`) is bounded
  below with the constant of `saturate`, by `det_transpose`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
open Filter Topology Metric
open scoped Matrix
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration (dualF dualF_dualF dual_framed)
open OAI.NumberTheory.Transcendence.Groups (dotPerp_comap)

variable {α : Type} {m n : ℕ}

/-- The dual family `Φ⁻ᵀ`: it shows the annihilator flag, with degrees `-d`. -/
def dualFam (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) : α → ℂ → Matrix (Fin m) (Fin m) ℂ :=
  fun y s => ((Φ y s)⁻¹)ᵀ

/-- The derivative of the inverse: `(Φ⁻¹)' Φ = -Φ⁻¹ Φ'`, from `Φ⁻¹ Φ = 1` on the disc. -/
theorem entryDeriv_inv_mul {W : Set α} {d : Fin m → ℤ} {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ}
    {r C : ℝ} (h : FrameFamilyBounds W d Φ r C) {y : α} (hy : y ∈ W) {s : ℂ} (hs : ‖s‖ < r) :
    entryDeriv (fun t => (Φ y t)⁻¹) s * Φ y s = -((Φ y s)⁻¹ * entryDeriv (Φ y) s) := by
  have hdet : (Φ y s).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (h y hy s hs).2.1).ne_zero
  have hinvd : ∀ a b, DifferentiableAt ℂ (fun t => (Φ y t)⁻¹ a b) s :=
    differentiableAt_inv_entry (h y hy s hs).1 hdet
  rw [eq_neg_iff_add_eq_zero]
  ext i j
  have hEq : (fun t => ((Φ y t)⁻¹ * Φ y t) i j) =ᶠ[𝓝 s]
      fun _ => (1 : Matrix (Fin m) (Fin m) ℂ) i j := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hs)] with t ht
    rw [Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (h y hy t (mem_ball_zero_iff.mp ht)).2.1)]
  have hD : HasDerivAt (fun t => ((Φ y t)⁻¹ * Φ y t) i j)
      (∑ k, (deriv (fun t => (Φ y t)⁻¹ i k) s * Φ y s k j +
        (Φ y s)⁻¹ i k * deriv (fun t => Φ y t k j) s)) s := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ =>
      (hinvd i k).hasDerivAt.mul ((h y hy s hs).1 k j).hasDerivAt
  have h0 : HasDerivAt (fun t => ((Φ y t)⁻¹ * Φ y t) i j) 0 s :=
    (hasDerivAt_const s _).congr_of_eventuallyEq hEq
  have := hD.unique h0
  simpa [Matrix.mul_apply, entryDeriv, Finset.sum_add_distrib] using this

/-- **Uniform bounds pass to the dual family** `Φ⁻ᵀ`, with degrees `-d`: its logarithmic
derivative is `-(Φ⁻¹ Φ')ᵀ`. -/
theorem dual_bounds {W : Set α} {d : Fin m → ℤ} {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ}
    {r C : ℝ} (h : FrameFamilyBounds W d Φ r C) :
    FrameFamilyBounds W (-d) (dualFam Φ) r (max C ((m : ℝ) * ((m : ℝ) * (C * C) * C))) := by
  intro y hy s hs
  have hr : ‖(0 : ℂ)‖ < r := by
    rw [norm_zero]
    exact lt_of_le_of_lt (norm_nonneg s) hs
  obtain ⟨hd, hu, hb, hib, -, hgr, hlip⟩ := h y hy s hs
  have hU : IsUnit (Φ y s).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hU0 : IsUnit (Φ y 0).det := (Matrix.isUnit_iff_isUnit_det _).mp (h y hy 0 hr).2.1
  have hCC : C ≤ max C ((m : ℝ) * ((m : ℝ) * (C * C) * C)) := le_max_left _ _
  have hinvT : (dualFam Φ y s)⁻¹ = (Φ y s)ᵀ := by
    rw [dualFam, Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ (by rwa [Matrix.det_transpose])]
  have hderT : entryDeriv (dualFam Φ y) s = (entryDeriv (fun t => (Φ y t)⁻¹) s)ᵀ := rfl
  have hlog : (dualFam Φ y s)⁻¹ * entryDeriv (dualFam Φ y) s =
      -((Φ y s)⁻¹ * entryDeriv (Φ y) s)ᵀ := by
    rw [hinvT, hderT, ← Matrix.transpose_mul, entryDeriv_inv_mul h hy hs, Matrix.transpose_neg]
  refine ⟨fun i j => differentiableAt_inv_entry hd hU.ne_zero j i, ?_, fun i j => ?_,
    fun i j => ?_, fun i j => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    rw [dualFam, Matrix.det_transpose]
    exact Matrix.isUnit_nonsing_inv_det _ hU
  · exact (hib j i).trans hCC
  · rw [hinvT]
    exact (hb j i).trans hCC
  · rw [hlog]
    simp only [Matrix.neg_apply, norm_neg, Matrix.transpose_apply]
    exact ((h y hy s hs).2.2.2.2.1 j i).trans hCC
  · rw [hlog]
    have : d j < d i - 1 := by simp only [Pi.neg_apply] at hij; omega
    simp only [Matrix.neg_apply, Matrix.transpose_apply, hgr j i this, neg_zero]
  · have hid : (Φ y s)⁻¹ - (Φ y 0)⁻¹ = (Φ y s)⁻¹ * (Φ y 0 - Φ y s) * (Φ y 0)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU0,
        Matrix.mul_one, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
    have hib0 := (h y hy 0 hr).2.2.2.1
    have hdiff : ∀ a b, ‖(Φ y 0 - Φ y s) a b‖ ≤ C * ‖s‖ := fun a b => by
      rw [Matrix.sub_apply, norm_sub_rev]
      exact hlip a b
    have h2 := norm_mul_apply_le _ _ (norm_mul_apply_le _ _ hib hdiff) hib0 j i
    show ‖(Φ y s)⁻¹ j i - (Φ y 0)⁻¹ j i‖ ≤ _
    rw [← Matrix.sub_apply, hid]
    refine h2.trans ?_
    simp only [Fintype.card_fin]
    have : (m : ℝ) * ((m : ℝ) * (C * (C * ‖s‖)) * C) =
        (m : ℝ) * ((m : ℝ) * (C * C) * C) * ‖s‖ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- The dual of the flag shown by `A`, for the dot product, is shown by `A⁻ᵀ` with degrees
`-d` (OAI's `dual_framed`). -/
theorem dualF_push_std {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (hA : IsUnit A.det)
    (d : Fin k → ℤ) : dualF (push A (std d)) = push ((A⁻¹)ᵀ) (std (-d)) :=
  dual_framed (Matrix.nonsingInvUnit A hA) d

/-- The dual of a preimage flag is the image of the dual under the transpose. -/
theorem dualF_pull (g : Matrix (Fin m) (Fin n) ℂ) (F : Tape ℂ (Fin m)) :
    dualF (pull g F) = push gᵀ (dualF F) := by
  funext i
  exact dotPerp_comap (F (1 - i)) g

/-- A frame showing the dual flag gives, after `⁻ᵀ`, a frame showing the flag. -/
theorem shows_of_dual {F : Tape ℂ (Fin n)} {e : Fin n → ℤ} {Ψ : Matrix (Fin n) (Fin n) ℂ}
    (h : Shows (dualF F) (-e) Ψ) : Shows F e ((Ψ⁻¹)ᵀ) := by
  have hU : IsUnit Ψ.det := (Matrix.isUnit_iff_isUnit_det _).mp h.unit
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr ?_, ?_⟩
  · rw [Matrix.det_transpose]
    exact Matrix.isUnit_nonsing_inv_det _ hU
  · have := dualF_push_std Ψ hU (-e)
    rw [h.eq, neg_neg, dualF_dualF] at this
    exact this.symm

/-- The dual raw frame `Ψ'_j = P'_{-e_j} v_j` of the quotient by `gᵀ` of the dual flag. -/
def dualRaw (g : Matrix (Fin m) (Fin n) ℂ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ)
    (e : Fin n → ℤ) (σ : Fin n → Fin m) (ρ : ∀ p, StepIx (-e) p → Fin n)
    (v : Fin n → Fin n → ℂ) (y : α) (s : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => Matrix.mulVec (stepProj gᵀ (dualFam Φ) (-e) σ ρ ((-e) j) y s) (v j) i

/-- **The saturated frame of a sub step**, by duality (addendum, `prop:disks` (D5) and (M3)).
The sub flag `g⁻¹ F` is the annihilator of the quotient `gᵀ F^⊥` of the dual flag, which `Φ⁻ᵀ`
shows with degrees `-d`; `saturate` for the dual data gives `Ψ'`, and `Ψ = Ψ'⁻ᵀ`. -/
theorem saturate_into (W : Set α) (d : Fin m → ℤ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ)
    {r C : ℝ} (hr : 0 < r) (hΦ : FrameFamilyBounds W d Φ r C)
    (g : α → Matrix (Fin m) (Fin n) ℂ) (e : Fin n → ℤ) (σ : Fin n → Fin m)
    (hσ : ∀ j, d (σ j) = e j) (ρ : ∀ p, StepIx (-e) p → Fin n)
    (v : Fin n → Fin n → ℂ) {K c₀ cv : ℝ} {a : ℕ} (hc₀ : 0 < c₀) (hcv : 0 < cv)
    (rank : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → ∀ p,
      (fullBlock (g y)ᵀ (dualFam Φ) (-d) p y s).rank ≤ Fintype.card (StepIx (-e) p))
    (minor : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → ∀ p,
      ((stepBlock (g y)ᵀ (dualFam Φ) (-e) σ p y s).submatrix (ρ p) id).det ≠ 0 ∧
      ∀ τ : StepIx (-e) p → Fin n,
        ‖((stepBlock (g y)ᵀ (dualFam Φ) (-e) σ p y s).submatrix τ id).det‖ ≤
        K * ‖((stepBlock (g y)ᵀ (dualFam Φ) (-e) σ p y s).submatrix (ρ p) id).det‖)
    (full : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r →
      c₀ * ‖s‖ ^ a ≤ ‖(((Φ y s)⁻¹ * g y).submatrix σ id).det‖)
    (lower : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → cv ≤ ‖(dualRaw (g y) Φ e σ ρ v y s).det‖) :
    ∃ r' C' c₁ : ℝ, 0 < r' ∧ r' ≤ r ∧ 0 < C' ∧ 0 < c₁ ∧
      ∃ Ψ : α → ℂ → Matrix (Fin n) (Fin n) ℂ, FrameFamilyBounds W e Ψ r' C' ∧
      (∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' → Ψ y s = ((dualRaw (g y) Φ e σ ρ v y s)⁻¹)ᵀ) ∧
      (∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' →
        Shows (pull (g y) (push (Φ y s) (std d))) e (Ψ y s)) ∧
      (∀ y ∈ W, ∀ p (x : Fin n → ℂ), x ∈ push (Ψ y 0) (std e) p ↔
        ∃ w : ℂ → Fin n → ℂ, AnalyticAt ℂ w 0 ∧
          (∀ᶠ s in 𝓝[≠] 0, w s ∈ pull (g y) (push (Φ y s) (std d)) p) ∧ w 0 = x) ∧
      ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' →
        c₁ * ‖s‖ ^ a ≤ ‖(((Φ y s)⁻¹ * g y * Ψ y s).submatrix σ id).det‖ := by
  have hσ' : ∀ j, (-d) (σ j) = (-e) j := fun j => by simp [hσ j]
  have hfull : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r →
      c₀ * ‖s‖ ^ a ≤ ‖(((g y)ᵀ * dualFam Φ y s).submatrix id σ).det‖ := by
    intro y hy s hs hsr
    have : ((g y)ᵀ * dualFam Φ y s).submatrix id σ = (((Φ y s)⁻¹ * g y).submatrix σ id)ᵀ := by
      rw [dualFam, ← Matrix.transpose_mul, Matrix.transpose_submatrix]
    rw [this, Matrix.det_transpose]
    exact full y hy s hs hsr
  obtain ⟨r', C', c₁, hr', hr'r, hC', hc₁, Ψ', hb, hexp, hsh, -, hmin⟩ :=
    saturate W (-d) (dualFam Φ) hr (dual_bounds hΦ) (fun y => (g y)ᵀ) (-e) σ hσ' ρ v hc₀ hcv
      rank minor hfull lower
  have hb' : FrameFamilyBounds W e (dualFam Ψ') r'
      (max C' ((n : ℝ) * ((n : ℝ) * (C' * C') * C'))) := by
    have := dual_bounds hb
    rwa [neg_neg] at this
  have hshows : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' →
      Shows (pull (g y) (push (Φ y s) (std d))) e (dualFam Ψ' y s) := by
    intro y hy s hs hsr
    have hU : IsUnit (Φ y s).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hΦ y hy s (by linarith)).2.1
    have h := hsh y hy s hs hsr
    have h1 : push (dualFam Φ y s) (std (-d)) = dualF (push (Φ y s) (std d)) :=
      (dualF_push_std (Φ y s) hU d).symm
    rw [h1, ← dualF_pull] at h
    exact shows_of_dual h
  refine ⟨r', max C' ((n : ℝ) * ((n : ℝ) * (C' * C') * C')), c₁, hr', hr'r,
    lt_of_lt_of_le hC' (le_max_left _ _), hc₁, dualFam Ψ', hb', ?_, hshows, ?_, ?_⟩
  · intro y hy s hs hsr
    have : Ψ' y s = dualRaw (g y) Φ e σ ρ v y s := by
      ext i j
      exact hexp y hy s hs hsr i j
    simp only [dualFam, this]
  · intro y hy p x
    have hr0 : ‖(0 : ℂ)‖ < r' := by simpa using hr'
    exact saturation_iff (F := fun s => pull (g y) (push (Φ y s) (std d))) hr'
      (fun s hs => (hb' y hy s hs).1)
      ((Matrix.isUnit_iff_isUnit_det _).mp (hb' y hy 0 hr0).2.1).ne_zero
      (hshows y hy) p x
  · intro y hy s hs hsr
    have : (((Φ y s)⁻¹ * g y * dualFam Ψ' y s).submatrix σ id) =
        (((Ψ' y s)⁻¹ * (g y)ᵀ * dualFam Φ y s).submatrix id σ)ᵀ := by
      rw [Matrix.transpose_submatrix]
      congr 1
      simp only [dualFam, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [this, Matrix.det_transpose]
    exact hmin y hy s hs hsr

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
