import SectionConjecture.LogBound.SeedEstimates.FamilyFrames

/-!
# The saturated frame of a quotient step

Addendum, Prop. "The moving system" (M3), and `prop:disks` (D5). At a node of the tree, the
output flag is the image of the leaf flag under a matrix that is constant along the disc. The
generated Laurent flags extend holomorphically through `s = 0`, with a simultaneous adapted
frame that is uniform in the base.

On the punctured disc the frame is built from the projections `P_p = N_p (N_p[R_p])⁻¹ π_{R_p}`
onto the image steps. Cramer's rule with a dominating graded minor bounds them, and the frame
extends over `s = 0` by Riemann's removable singularity theorem. At `s = 0` its flag is the
saturation of the image flag, not the image: uniform filtered splittings hold only on the circle.

## Main results

* `saturate`: the uniformly bounded saturated frame (`FrameFamilyBounds`). Off the centre it is
  given explicitly as `Ψ_j = P_{e_j} v_j` and shows the image flag. Its flag at the centre is the
  saturation, and the graded minor of `Ψ⁻¹ f Φ` is bounded below.
* `saturation_iff`: the flag at the centre of a holomorphic frame that shows a family of flags
  off the centre.
* `removable_bound`, `cauchy_half`: bounded removable singularities and Cauchy's estimate.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
open Filter Topology Metric

/-- The removable singularity at `0` of a bounded holomorphic function on the punctured disc,
with the same bound. -/
theorem removable_bound {g : ℂ → ℂ} {r B : ℝ}
    (hd : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → DifferentiableAt ℂ g s)
    (hb : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → ‖g s‖ ≤ B) (hr : 0 < r) :
    (∀ s : ℂ, ‖s‖ < r → DifferentiableAt ℂ (Function.update g 0 (limUnder (𝓝[≠] 0) g)) s) ∧
    (∀ s : ℂ, ‖s‖ < r → ‖Function.update g 0 (limUnder (𝓝[≠] 0) g) s‖ ≤ B) := by
  set G := Function.update g 0 (limUnder (𝓝[≠] (0 : ℂ)) g)
  have hU : ball (0 : ℂ) r ∈ 𝓝 0 := ball_mem_nhds 0 hr
  have hd' : DifferentiableOn ℂ g (ball 0 r \ {0}) := fun s hs =>
    (hd s hs.2 (by simpa using hs.1)).differentiableWithinAt
  have hb' : BddAbove (norm ∘ g '' (ball 0 r \ {0})) :=
    ⟨B, by rintro _ ⟨s, hs, rfl⟩; exact hb s hs.2 (by simpa using hs.1)⟩
  have D : DifferentiableOn ℂ G (ball 0 r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove hU hd' hb'
  have hdiff : ∀ s : ℂ, ‖s‖ < r → DifferentiableAt ℂ G s := fun s hs =>
    D.differentiableAt (isOpen_ball.mem_nhds (by simpa using hs))
  refine ⟨hdiff, fun s hs => ?_⟩
  by_cases h0 : s = 0
  · subst h0
    have ht : Tendsto G (𝓝[≠] 0) (𝓝 (G 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hdiff 0 hs).continuousAt.tendsto
    refine le_of_tendsto ht.norm ?_
    have : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r :=
      nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
    filter_upwards [this, self_mem_nhdsWithin] with t ht hne
    have hne' : t ≠ 0 := Set.mem_compl_singleton_iff.mp hne
    rw [show G t = g t from Function.update_of_ne hne' _ _]
    exact hb t hne' (by simpa using ht)
  · rw [show G s = g s from Function.update_of_ne h0 _ _]
    exact hb s h0 hs

/-- Cauchy's estimate on the half disc, and the resulting Lipschitz bound at the centre. -/
theorem cauchy_half {g : ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hd : ∀ s : ℂ, ‖s‖ < r → DifferentiableAt ℂ g s) (hb : ∀ s : ℂ, ‖s‖ < r → ‖g s‖ ≤ B) :
    (∀ s : ℂ, ‖s‖ < r / 2 → ‖deriv g s‖ ≤ B / (r / 2)) ∧
    ∀ s : ℂ, ‖s‖ < r / 2 → ‖g s - g 0‖ ≤ B / (r / 2) * ‖s‖ := by
  have hderiv : ∀ s : ℂ, ‖s‖ < r / 2 → ‖deriv g s‖ ≤ B / (r / 2) := by
    intro s hs
    have hsub : closedBall s (r / 2) ⊆ ball (0 : ℂ) r := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball, dist_zero_right]
      calc ‖z‖ = ‖(z - s) + s‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - s‖ + ‖s‖ := norm_add_le _ _
        _ < r := by linarith
    have hDo : DifferentiableOn ℂ g (closedBall s (r / 2)) := fun z hz =>
      (hd z (by simpa using hsub hz)).differentiableWithinAt
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ ?_
    · rw [← closure_ball s (by linarith : r / 2 ≠ 0)] at hDo
      exact hDo.diffContOnCl
    · intro z hz
      exact hb z (by simpa using hsub (sphere_subset_closedBall hz))
  refine ⟨hderiv, fun s hs => ?_⟩
  have := (convex_ball (0 : ℂ) (r / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hd x (by have := mem_ball_zero_iff.mp hx; linarith))
    (fun x hx => hderiv x (mem_ball_zero_iff.mp hx))
    (mem_ball_self (by linarith)) (mem_ball_zero_iff.mpr hs)
  simpa using this

/-- The determinant of a matrix with entries bounded by `B`. -/
theorem norm_det_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {B : ℝ} (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (n.factorial : ℝ) * B ^ n := by
  have := Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) h
  simpa [nsmul_eq_mul] using this

/-- The entries of the inverse of a matrix with entries bounded by `B` and determinant at
least `c`. -/
theorem norm_inv_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {B c : ℝ} (hc : 0 < c)
    (h : ∀ i j, ‖A i j‖ ≤ B) (hd : c ≤ ‖A.det‖) (i j : Fin n) :
    ‖A⁻¹ i j‖ ≤ (n.factorial : ℝ) * max B 1 ^ n / c := by
  have hdet : A.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hd
    linarith
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, norm_mul, norm_inv,
    Matrix.adjugate_apply]
  have hupd : ∀ a b, ‖(A.updateRow j (Pi.single i 1)) a b‖ ≤ max B 1 := by
    intro a b
    by_cases ha : a = j
    · subst ha
      rw [Matrix.updateRow_self]
      by_cases hb : b = i
      · subst hb; simp
      · simp [hb]
    · rw [Matrix.updateRow_ne ha]
      exact (h a b).trans (le_max_left _ _)
  have h1 := norm_det_le hupd
  have hpos : 0 < ‖A.det‖ := norm_pos_iff.mpr hdet
  rw [inv_mul_eq_div, div_le_div_iff₀ hpos hc]
  calc ‖(A.updateRow j (Pi.single i 1)).det‖ * c
      ≤ ((n.factorial : ℝ) * max B 1 ^ n) * c := by gcongr
    _ ≤ ((n.factorial : ℝ) * max B 1 ^ n) * ‖A.det‖ := by
        gcongr

variable {α : Type} {m n : ℕ}

/-- The indices of the target of degree at least `p`. -/
abbrev StepIx (e : Fin n → ℤ) (p : ℤ) : Type := {j : Fin n // p ≤ e j}

/-- The selected columns of `f Φ` of degree at least `p`. -/
def stepBlock (f : Matrix (Fin n) (Fin m) ℂ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ)
    (e : Fin n → ℤ) (σ : Fin n → Fin m) (p : ℤ) (y : α) (s : ℂ) :
    Matrix (Fin n) (StepIx e p) ℂ :=
  (f * Φ y s).submatrix id fun j => σ j.1

/-- All the columns of `f Φ` of degree at least `p`: they span the image of the step `p`. -/
def fullBlock (f : Matrix (Fin n) (Fin m) ℂ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ)
    (d : Fin m → ℤ) (p : ℤ) (y : α) (s : ℂ) : Matrix (Fin n) {i : Fin m // p ≤ d i} ℂ :=
  (f * Φ y s).submatrix id fun i => i.1

/-- The row selection `R_p` as a matrix. -/
def rowSel {e : Fin n → ℤ} {p : ℤ} (ρ : StepIx e p → Fin n) : Matrix (StepIx e p) (Fin n) ℂ :=
  Matrix.of fun j i => if ρ j = i then 1 else 0

/-- The projection `P_p = N_p (N_p[R_p])⁻¹ π_{R_p}` onto the image of the step `p` (junk where
the selected minor vanishes). -/
def stepProj (f : Matrix (Fin n) (Fin m) ℂ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ)
    (e : Fin n → ℤ) (σ : Fin n → Fin m) (ρ : ∀ p, StepIx e p → Fin n) (p : ℤ) (y : α)
    (s : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  stepBlock f Φ e σ p y s * ((stepBlock f Φ e σ p y s).submatrix (ρ p) id)⁻¹ * rowSel (ρ p)

section Linear

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

/-- Cramer's rule for `N M⁻¹`, where `M` consists of the rows `ρ` of `N`: each entry is a
ratio of two maximal minors of `N`. -/
theorem mul_inv_rows_apply (N : Matrix ι κ ℂ) (ρ : κ → ι) (i : ι) (j : κ) :
    (N * (N.submatrix ρ id)⁻¹) i j =
      (N.submatrix ρ id).det⁻¹ * (N.submatrix (Function.update ρ j i) id).det := by
  set M := N.submatrix ρ id
  have hrow : N.submatrix (Function.update ρ j i) id = M.updateRow j (N i) := by
    ext a b
    by_cases ha : a = j
    · subst ha; simp [M]
    · simp [M, ha, Function.update_of_ne]
  have hadj : (N * M.adjugate) i j = (M.updateRow j (N i)).det := by
    rw [← Matrix.det_transpose, ← Matrix.updateCol_transpose, ← Matrix.cramer_apply,
      Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hrow, Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    hadj]

/-- The entries of `N M⁻¹` are bounded by the domination constant of the selected minor. -/
theorem norm_mul_inv_rows_le (N : Matrix ι κ ℂ) (ρ : κ → ι) (h : (N.submatrix ρ id).det ≠ 0)
    {K : ℝ} (hK : ∀ τ : κ → ι, ‖(N.submatrix τ id).det‖ ≤ K * ‖(N.submatrix ρ id).det‖)
    (i : ι) (j : κ) : ‖(N * (N.submatrix ρ id)⁻¹) i j‖ ≤ K := by
  rw [mul_inv_rows_apply, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr h), mul_comm]
  exact hK _

/-- The row selection applied to `N` gives the selected rows. -/
theorem rowSel_mul {e : Fin n → ℤ} {p : ℤ} (ρ : StepIx e p → Fin n) {κ' : Type} [Fintype κ']
    (N : Matrix (Fin n) κ' ℂ) : rowSel ρ * N = N.submatrix ρ id := by
  ext j b
  simp [rowSel, Matrix.mul_apply]

end Linear

section Projection

variable (f : Matrix (Fin n) (Fin m) ℂ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) (e : Fin n → ℤ)
  (σ : Fin n → Fin m) (ρ : ∀ p, StepIx e p → Fin n) (y : α) (s : ℂ)

/-- Where its selected minor is nonzero, `P_p` fixes the selected columns of the step `p`. -/
theorem stepProj_mul_block {p : ℤ} (h : ((stepBlock f Φ e σ p y s).submatrix (ρ p) id).det ≠ 0) :
    stepProj f Φ e σ ρ p y s * stepBlock f Φ e σ p y s = stepBlock f Φ e σ p y s := by
  unfold stepProj
  rw [Matrix.mul_assoc, rowSel_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.mul_one]

/-- The selected columns of a higher step are selected columns of a lower one. -/
theorem stepBlock_mono {p q : ℤ} (hpq : p ≤ q) :
    stepBlock f Φ e σ q y s =
      (stepBlock f Φ e σ p y s).submatrix id fun j => ⟨j.1, hpq.trans j.2⟩ := rfl

/-- The projections are nested: `P_p P_q = P_q` for `p ≤ q`. -/
theorem stepProj_mul_stepProj {p q : ℤ} (hpq : p ≤ q)
    (h : ((stepBlock f Φ e σ p y s).submatrix (ρ p) id).det ≠ 0) :
    stepProj f Φ e σ ρ p y s * stepProj f Φ e σ ρ q y s = stepProj f Φ e σ ρ q y s := by
  have hN : stepProj f Φ e σ ρ p y s * stepBlock f Φ e σ q y s = stepBlock f Φ e σ q y s := by
    have h1 := stepProj_mul_block f Φ e σ ρ y s h
    rw [stepBlock_mono f Φ e σ y s hpq]
    ext i j
    have := congrFun (congrFun h1 i) ⟨j.1, hpq.trans j.2⟩
    simpa [Matrix.mul_apply] using this
  unfold stepProj at hN ⊢
  simp only [← Matrix.mul_assoc] at hN ⊢
  rw [hN]

end Projection

section Image

variable {f : Matrix (Fin n) (Fin m) ℂ} {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ} {d : Fin m → ℤ}
  {e : Fin n → ℤ} {σ : Fin n → Fin m} {ρ : ∀ p, StepIx e p → Fin n} {y : α} {s : ℂ}

/-- The image of a coordinate step is spanned by the columns of degree at least `p`. -/
theorem push_std_eq_range (A : Matrix (Fin n) (Fin m) ℂ) (p : ℤ) :
    push A (std d) p =
      LinearMap.range ((A.submatrix id fun i : {i // p ≤ d i} => i.1).mulVecLin) := by
  apply le_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    have hu' : ∀ i, d i < p → u i = 0 := fun i hi => by
      simpa using (Submodule.mem_pi.mp hu) i hi
    refine ⟨fun i => u i.1, ?_⟩
    ext r
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => p ≤ d i) (by simp)
      (fun i => A r i * u i), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [hu' i (not_le.mp h), mul_zero]
  · rintro _ ⟨w, rfl⟩
    refine ⟨fun i => if h : p ≤ d i then w ⟨i, h⟩ else 0, ?_, ?_⟩
    · refine Submodule.mem_pi.mpr fun i hi => ?_
      have : ¬ p ≤ d i := not_le.mpr hi
      simp [this]
    · ext r
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      symm
      calc ∑ i : {i // p ≤ d i}, A r i.1 * w i
          = ∑ i : {i // p ≤ d i}, (A r i.1 * if h : p ≤ d i.1 then w ⟨i.1, h⟩ else 0) :=
            Finset.sum_congr rfl fun i _ => by simp [i.2]
        _ = ∑ x ∈ Finset.univ.filter (fun i => p ≤ d i),
              (A r x * if h : p ≤ d x then w ⟨x, h⟩ else 0) :=
            (Finset.sum_subtype _ (by simp)
              (fun x => A r x * if h : p ≤ d x then w ⟨x, h⟩ else 0)).symm
        _ = _ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with h <;> simp

/-- Where the selected minor is nonzero, the selected columns are linearly independent: the
range of the selected block has the dimension of the step. -/
theorem finrank_range_stepBlock (F : Matrix (Fin n) (Fin m) ℂ) (p : ℤ)
    (hdet : ((stepBlock F Φ e σ p y s).submatrix (ρ p) id).det ≠ 0) :
    Module.finrank ℂ (LinearMap.range (stepBlock F Φ e σ p y s).mulVecLin) =
      Fintype.card (StepIx e p) := by
  set N := stepBlock F Φ e σ p y s
  have hL : ((N.submatrix (ρ p) id)⁻¹ * rowSel (ρ p)) * N = 1 := by
    rw [Matrix.mul_assoc, rowSel_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
  have hinj : Function.Injective N.mulVecLin := by
    intro a b hab
    have := congrArg (((N.submatrix (ρ p) id)⁻¹ * rowSel (ρ p)).mulVecLin) hab
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec] at this
    exact this
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

/-- On the punctured disc the image of the step `p` is the range of the selected columns: they
lie in it and, by the rank hypothesis, span it. -/
theorem image_eq_range (F : Matrix (Fin n) (Fin m) ℂ) (hσ : ∀ j, d (σ j) = e j) (p : ℤ)
    (hdet : ((stepBlock F Φ e σ p y s).submatrix (ρ p) id).det ≠ 0)
    (hrank : (fullBlock F Φ d p y s).rank ≤ Fintype.card (StepIx e p)) :
    push F (push (Φ y s) (std d)) p = LinearMap.range (stepBlock F Φ e σ p y s).mulVecLin := by
  have hpush : push F (push (Φ y s) (std d)) p = push (F * Φ y s) (std d) p := by
    simp only [push, Matrix.mulVecLin_mul, Submodule.map_comp]
  rw [hpush, push_std_eq_range]
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨σ j.1, (hσ j.1).symm ▸ j.2⟩, rfl⟩
  · rw [finrank_range_stepBlock F p hdet]
    exact hrank

/-- On the punctured disc, a vector is in the image of the step `p` exactly when `P_p` fixes
it. -/
theorem mem_image_iff (F : Matrix (Fin n) (Fin m) ℂ) (hσ : ∀ j, d (σ j) = e j) (p : ℤ)
    (hdet : ((stepBlock F Φ e σ p y s).submatrix (ρ p) id).det ≠ 0)
    (hrank : (fullBlock F Φ d p y s).rank ≤ Fintype.card (StepIx e p)) (x : Fin n → ℂ) :
    x ∈ push F (push (Φ y s) (std d)) p ↔ (stepProj F Φ e σ ρ p y s).mulVec x = x := by
  rw [image_eq_range F hσ p hdet hrank]
  constructor
  · rintro ⟨w, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      stepProj_mul_block F Φ e σ ρ y s hdet]
  · intro hx
    refine ⟨((stepBlock F Φ e σ p y s).submatrix (ρ p) id)⁻¹ * rowSel (ρ p) |>.mulVec x, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    exact hx

end Image

section Holomorphic

variable {ι κ μ : Type} [Fintype κ]

/-- The determinant of a matrix with entries holomorphic at a point is holomorphic there. -/
theorem differentiableAt_det [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ} {s : ℂ}
    (h : ∀ i j, DifferentiableAt ℂ (fun t => A t i j) s) :
    DifferentiableAt ℂ (fun t => (A t).det) s := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    (DifferentiableAt.fun_finsetProd fun i _ => h _ _).const_mul _

/-- The entries of the inverse of a matrix with holomorphic entries are holomorphic where its
determinant does not vanish. -/
theorem differentiableAt_inv_entry [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ} {s : ℂ}
    (h : ∀ i j, DifferentiableAt ℂ (fun t => A t i j) s) (hd : (A s).det ≠ 0) (a b : ι) :
    DifferentiableAt ℂ (fun t => (A t)⁻¹ a b) s := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((differentiableAt_det h).inv hd).mul (differentiableAt_det fun c k => ?_)
  by_cases hc : c = b
  · subst hc
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne hc]
    exact h c k

/-- The entries of a product with a constant matrix on the left are holomorphic. -/
theorem differentiableAt_mul_entry (F : Matrix μ κ ℂ) {G : ℂ → Matrix κ ι ℂ} {s : ℂ}
    (h : ∀ a b, DifferentiableAt ℂ (fun t => G t a b) s) (i : μ) (j : ι) :
    DifferentiableAt ℂ (fun t => (F * G t) i j) s := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun l _ => (h l j).const_mul _

/-- A function continuous at `0` that vanishes on a punctured neighbourhood vanishes at `0`. -/
theorem eq_zero_of_punctured {g : ℂ → ℂ} (hc : ContinuousAt g 0)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), g s = 0) : g 0 = 0 :=
  tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h.mono fun _ h => h.symm))

/-- The entries of a product of matrices with bounded entries. -/
theorem norm_mul_apply_le (A : Matrix μ κ ℂ) (B : Matrix κ ι ℂ) {a b : ℝ}
    (hA : ∀ i k, ‖A i k‖ ≤ a) (hB : ∀ k j, ‖B k j‖ ≤ b) (i : μ) (j : ι) :
    ‖(A * B) i j‖ ≤ Fintype.card κ * (a * b) := by
  rw [Matrix.mul_apply]
  calc ‖∑ k, A i k * B k j‖ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : κ, a * b := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k))
    _ = _ := by simp

end Holomorphic

section Raw

variable (f : Matrix (Fin n) (Fin m) ℂ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) (e : Fin n → ℤ)
  (σ : Fin n → Fin m) (ρ : ∀ p, StepIx e p → Fin n) (v : Fin n → Fin n → ℂ) (y : α)

/-- `P_p x = Q_p (x ∘ R_p)` with `Q_p = N_p (N_p[R_p])⁻¹`. -/
theorem stepProj_mulVec (p : ℤ) (t : ℂ) (x : Fin n → ℂ) :
    Matrix.mulVec (stepProj f Φ e σ ρ p y t) x =
      Matrix.mulVec (stepBlock f Φ e σ p y t * ((stepBlock f Φ e σ p y t).submatrix (ρ p) id)⁻¹)
        (fun l => x (ρ p l)) := by
  unfold stepProj
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext l
  simp [rowSel, Matrix.mulVec, dotProduct]

/-- The entries of the raw frame `Ψ_j = P_{e_j} v_j` on the punctured disc. -/
def rawFrame (t : ℂ) (i j : Fin n) : ℂ :=
  Matrix.mulVec (stepProj f Φ e σ ρ (e j) y t) (v j) i

/-- The saturated frame: the raw frame, extended over `s = 0` by its limits. -/
def satFrame (s : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => Function.update (fun t => rawFrame f Φ e σ ρ v y t i j) 0
    (limUnder (𝓝[≠] 0) fun t => rawFrame f Φ e σ ρ v y t i j) s

/-- Off the centre the saturated frame is the raw frame. -/
theorem satFrame_of_ne {s : ℂ} (hs : s ≠ 0) :
    satFrame f Φ e σ ρ v y s = Matrix.of fun i j => rawFrame f Φ e σ ρ v y s i j := by
  ext i j
  simp [satFrame, Function.update_of_ne hs]

variable {f Φ e σ ρ v y}

/-- The raw frame is holomorphic where the selected minor of its step does not vanish. -/
theorem rawFrame_differentiableAt {s : ℂ} (hΦ : ∀ a b, DifferentiableAt ℂ (fun t => Φ y t a b) s)
    (i j : Fin n) (hdet : ((stepBlock f Φ e σ (e j) y s).submatrix (ρ (e j)) id).det ≠ 0) :
    DifferentiableAt ℂ (fun t => rawFrame f Φ e σ ρ v y t i j) s := by
  have hN : ∀ a b, DifferentiableAt ℂ (fun t => stepBlock f Φ e σ (e j) y t a b) s :=
    fun a b => differentiableAt_mul_entry f hΦ a (σ b.1)
  simp only [rawFrame, stepProj_mulVec]
  simp only [Matrix.mulVec, dotProduct, mul_inv_rows_apply]
  refine DifferentiableAt.fun_sum fun l _ => DifferentiableAt.mul_const ?_ _
  exact ((differentiableAt_det fun a b => hN _ _).inv hdet).mul
    (differentiableAt_det fun a b => hN _ _)

/-- The raw frame is bounded by the domination constant. -/
theorem rawFrame_norm_le {s : ℂ} {K V : ℝ} (hv : ∀ j k, ‖v j k‖ ≤ V) (i j : Fin n)
    (hdet : ((stepBlock f Φ e σ (e j) y s).submatrix (ρ (e j)) id).det ≠ 0)
    (hK : ∀ τ : StepIx e (e j) → Fin n, ‖((stepBlock f Φ e σ (e j) y s).submatrix τ id).det‖ ≤
      K * ‖((stepBlock f Φ e σ (e j) y s).submatrix (ρ (e j)) id).det‖) :
    ‖rawFrame f Φ e σ ρ v y s i j‖ ≤ n * (K * V) := by
  have hpos := norm_pos_iff.mpr hdet
  have hK1 : 1 ≤ K := by
    have := hK (ρ (e j))
    nlinarith
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv j i)
  rw [rawFrame, stepProj_mulVec]
  calc ‖Matrix.mulVec _ (fun l => v j (ρ (e j) l)) i‖
      ≤ ∑ _l : StepIx e (e j), K * V := by
        simp only [Matrix.mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (norm_mul_inv_rows_le _ _ hdet hK i l) (hv _ _) (norm_nonneg _)
          (by linarith)
    _ = Fintype.card (StepIx e (e j)) * (K * V) := by simp
    _ ≤ n * (K * V) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) hV)
        exact_mod_cast (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le

end Raw

section Flags

/-- The image steps decrease. -/
theorem push_push_std_anti (F : Matrix (Fin n) (Fin m) ℂ) (G : Matrix (Fin m) (Fin m) ℂ)
    (d : Fin m → ℤ) {p q : ℤ} (h : p ≤ q) :
    push F (push G (std d)) q ≤ push F (push G (std d)) p :=
  Submodule.map_mono (Submodule.map_mono fun _ hx => Submodule.mem_pi.mpr fun i hi =>
    (Submodule.mem_pi.mp hx) i (lt_of_lt_of_le hi h))

/-- The columns of an invertible matrix satisfying a condition are linearly independent. -/
theorem finrank_range_cols {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A.det) (P : Fin n → Prop)
    [DecidablePred P] :
    Module.finrank ℂ (LinearMap.range (A.submatrix id fun i : {i // P i} => i.1).mulVecLin) =
      Fintype.card {i // P i} := by
  have hL : A⁻¹.submatrix (fun i : {i // P i} => i.1) id *
      A.submatrix id (fun i : {i // P i} => i.1) = 1 := by
    rw [← Matrix.submatrix_mul A⁻¹ A (fun i : {i // P i} => i.1) id (fun i : {i // P i} => i.1)
      Function.bijective_id, Matrix.nonsing_inv_mul _ hA,
      Matrix.submatrix_one _ Subtype.val_injective]
  have hinj : Function.Injective (A.submatrix id fun i : {i // P i} => i.1).mulVecLin := by
    intro a b hab
    have := congrArg (A⁻¹.submatrix (fun i : {i // P i} => i.1) id).mulVecLin hab
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec] at this
    exact this
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

/-- A vector in a step of the flag shown by `Ψ` has coordinates in that step. -/
theorem inv_mulVec_mem_std {F : Tape ℂ (Fin n)} {e : Fin n → ℤ} {Ψ : Matrix (Fin n) (Fin n) ℂ}
    (h : Shows F e Ψ) {p : ℤ} {x : Fin n → ℂ} (hx : x ∈ F p) :
    Matrix.mulVec Ψ⁻¹ x ∈ std e p := by
  rw [← h.eq] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  have hdet : IsUnit Ψ.det := (Matrix.isUnit_iff_isUnit_det _).mp h.unit
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using hu

/-- **Saturation.** If `Ψ` is a holomorphic frame on the disc, invertible at `0`, which shows
the flags `F s` off the centre, then its flag at `0` consists of the values at `0` of the
analytic sections lying in `F s` near `0`. -/
theorem saturation_iff {Ψ : ℂ → Matrix (Fin n) (Fin n) ℂ} {F : ℂ → Tape ℂ (Fin n)}
    {e : Fin n → ℤ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ s : ℂ, ‖s‖ < r → ∀ i j, DifferentiableAt ℂ (fun t => Ψ t i j) s)
    (h0 : (Ψ 0).det ≠ 0) (hs : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → Shows (F s) e (Ψ s))
    (p : ℤ) (x : Fin n → ℂ) :
    x ∈ push (Ψ 0) (std e) p ↔ ∃ w : ℂ → Fin n → ℂ, AnalyticAt ℂ w 0 ∧
      (∀ᶠ s in 𝓝[≠] 0, w s ∈ F s p) ∧ w 0 = x := by
  have hball : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r :=
    nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun s => Matrix.mulVec (Ψ s) u, ?_, ?_, rfl⟩
    · refine DifferentiableOn.analyticAt (fun t ht => ?_) (ball_mem_nhds 0 hr)
      refine (differentiableAt_pi.mpr fun i => ?_).differentiableWithinAt
      simp only [Matrix.mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun k _ =>
        (hd t (by simpa using ht) i k).mul_const _
    · filter_upwards [hball, self_mem_nhdsWithin] with t ht hne
      rw [← (hs t hne (by simpa using ht)).eq]
      exact Submodule.mem_map_of_mem hu
  · rintro ⟨w, hw, hev, rfl⟩
    have hu : ∀ i, e i < p → (Matrix.mulVec (Ψ 0)⁻¹ (w 0)) i = 0 := by
      intro i hi
      refine eq_zero_of_punctured (g := fun t => (Matrix.mulVec (Ψ t)⁻¹ (w t)) i) ?_ ?_
      · have hwd := differentiableAt_pi.mp hw.differentiableAt
        simp only [Matrix.mulVec, dotProduct]
        exact (DifferentiableAt.fun_sum fun k _ =>
          (differentiableAt_inv_entry (hd 0 (by simpa using hr)) h0 i k).mul (hwd k)).continuousAt
      · filter_upwards [hball, self_mem_nhdsWithin, hev] with t ht hne hwt
        have := inv_mulVec_mem_std (hs t hne (by simpa using ht)) hwt
        simpa using (Submodule.mem_pi.mp this) i hi
    have hdet : IsUnit (Ψ 0).det := isUnit_iff_ne_zero.mpr h0
    refine ⟨Matrix.mulVec (Ψ 0)⁻¹ (w 0),
      Submodule.mem_pi.mpr fun i hi => by simpa using hu i hi, ?_⟩
    simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet]

end Flags

section Saturated

variable {f : Matrix (Fin n) (Fin m) ℂ} {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ} {d : Fin m → ℤ}
  {e : Fin n → ℤ} {σ : Fin n → Fin m} {ρ : ∀ p, StepIx e p → Fin n} {v : Fin n → Fin n → ℂ}
  {y : α} {r : ℝ}

/-- The saturated frame is holomorphic and bounded on the whole disc. -/
theorem satFrame_bound {K V : ℝ} (hr : 0 < r)
    (hΦ : ∀ s : ℂ, ‖s‖ < r → ∀ a b, DifferentiableAt ℂ (fun t => Φ y t a b) s)
    (hmin : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → ∀ p,
      ((stepBlock f Φ e σ p y s).submatrix (ρ p) id).det ≠ 0 ∧
      ∀ τ : StepIx e p → Fin n, ‖((stepBlock f Φ e σ p y s).submatrix τ id).det‖ ≤
        K * ‖((stepBlock f Φ e σ p y s).submatrix (ρ p) id).det‖)
    (hv : ∀ j k, ‖v j k‖ ≤ V) (s : ℂ) (hs : ‖s‖ < r) (i j : Fin n) :
    DifferentiableAt ℂ (fun t => satFrame f Φ e σ ρ v y t i j) s ∧
      ‖satFrame f Φ e σ ρ v y s i j‖ ≤ n * (K * V) := by
  have := removable_bound (g := fun t => rawFrame f Φ e σ ρ v y t i j) (B := n * (K * V))
    (fun t ht htr => rawFrame_differentiableAt (hΦ t htr) i j (hmin t ht htr (e j)).1)
    (fun t ht htr => rawFrame_norm_le hv i j (hmin t ht htr (e j)).1 (hmin t ht htr (e j)).2) hr
  exact ⟨this.1 s hs, this.2 s hs⟩

/-- The determinant of the saturated frame is bounded below on the whole disc. -/
theorem satFrame_det {cv : ℝ} (hr : 0 < r)
    (hd : ∀ s : ℂ, ‖s‖ < r → ∀ i j, DifferentiableAt ℂ (fun t => satFrame f Φ e σ ρ v y t i j) s)
    (hlow : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → cv ≤ ‖(Matrix.of fun i j =>
      Matrix.mulVec (stepProj f Φ e σ ρ (e j) y s) (v j) i).det‖) (s : ℂ) (hs : ‖s‖ < r) :
    cv ≤ ‖(satFrame f Φ e σ ρ v y s).det‖ := by
  by_cases h0 : s = 0
  · subst h0
    have hc := (differentiableAt_det (hd 0 hs)).continuousAt.norm
    refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))) ?_
    have hball : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ ball (0 : ℂ) r :=
      nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
    filter_upwards [hball, self_mem_nhdsWithin] with t ht hne
    have hne' : t ≠ 0 := Set.mem_compl_singleton_iff.mp hne
    rw [satFrame_of_ne _ _ _ _ _ _ _ hne']
    exact hlow t hne' (by simpa using ht)
  · rw [satFrame_of_ne _ _ _ _ _ _ _ h0]
    exact hlow s h0 hs

/-- Off the centre the saturated frame shows the image flag. -/
theorem satFrame_shows (hσ : ∀ j, d (σ j) = e j) {s : ℂ} (hs : s ≠ 0)
    (hdet : ∀ p, ((stepBlock f Φ e σ p y s).submatrix (ρ p) id).det ≠ 0)
    (hrank : ∀ p, (fullBlock f Φ d p y s).rank ≤ Fintype.card (StepIx e p))
    (hunit : (satFrame f Φ e σ ρ v y s).det ≠ 0) :
    Shows (push f (push (Φ y s) (std d))) e (satFrame f Φ e σ ρ v y s) := by
  have hU : IsUnit (satFrame f Φ e σ ρ v y s).det := isUnit_iff_ne_zero.mpr hunit
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hU, funext fun q => ?_⟩
  rw [push_std_eq_range]
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hmem : Matrix.mulVec (stepProj f Φ e σ ρ (e j.1) y s) (v j.1) ∈
        push f (push (Φ y s) (std d)) q := by
      refine push_push_std_anti f (Φ y s) d j.2 ?_
      rw [mem_image_iff f hσ (e j.1) (hdet _) (hrank _), Matrix.mulVec_mulVec,
        stepProj_mul_stepProj f Φ e σ ρ y s le_rfl (hdet _)]
    rw [SetLike.mem_coe]
    convert hmem using 1
    ext i
    simp [satFrame_of_ne _ _ _ _ _ _ _ hs, rawFrame]
  · rw [finrank_range_cols hU, image_eq_range f hσ q (hdet q) (hrank q),
      finrank_range_stepBlock f q (hdet q)]

/-- Off the centre the saturated frame is Griffiths transversal: the derivative of its column
`j` lies in the step `e j - 1` of the image flag, which it shows. -/
theorem satFrame_griffiths (hσ : ∀ j, d (σ j) = e j) {s : ℂ} (hs : s ≠ 0)
    (hΦd : ∀ a b, DifferentiableAt ℂ (fun t => Φ y t a b) s) (hΦu : IsUnit (Φ y s))
    (hgr : ∀ a b, d a < d b - 1 → ((Φ y s)⁻¹ * entryDeriv (Φ y) s) a b = 0)
    (hsh : Shows (push f (push (Φ y s) (std d))) e (satFrame f Φ e σ ρ v y s)) (i j : Fin n)
    (hdet : ((stepBlock f Φ e σ (e j) y s).submatrix (ρ (e j)) id).det ≠ 0)
    (hij : e i < e j - 1) :
    ((satFrame f Φ e σ ρ v y s)⁻¹ * entryDeriv (satFrame f Φ e σ ρ v y) s) i j = 0 := by
  let c : ℂ → StepIx e (e j) → ℂ := fun t =>
    Matrix.mulVec ((stepBlock f Φ e σ (e j) y t).submatrix (ρ (e j)) id)⁻¹ fun l => v j (ρ (e j) l)
  have hc : ∀ k, DifferentiableAt ℂ (fun t => c t k) s := fun k => by
    simp only [c, Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun l _ =>
      (differentiableAt_inv_entry (fun a b => differentiableAt_mul_entry f hΦd _ _) hdet k
        l).mul_const _
  have hraw : ∀ i', ∀ᶠ t in 𝓝 s, satFrame f Φ e σ ρ v y t i' j =
      ∑ k, (∑ l, f i' l * Φ y t l (σ k.1)) * c t k := by
    intro i'
    filter_upwards [eventually_ne_nhds hs] with t ht
    rw [satFrame_of_ne _ _ _ _ _ _ _ ht]
    simp only [Matrix.of_apply, rawFrame, stepProj_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have hderiv : ∀ i', deriv (fun t => satFrame f Φ e σ ρ v y t i' j) s =
      ∑ k, ((∑ l, f i' l * entryDeriv (Φ y) s l (σ k.1)) * c s k +
        (∑ l, f i' l * Φ y s l (σ k.1)) * deriv (fun t => c t k) s) := by
    intro i'
    rw [Filter.EventuallyEq.deriv_eq (hraw i')]
    refine HasDerivAt.deriv (HasDerivAt.fun_sum fun k _ => ?_)
    refine HasDerivAt.mul (HasDerivAt.fun_sum fun l _ => ?_) (hc k).hasDerivAt
    exact ((hΦd l (σ k.1)).hasDerivAt).const_mul (f i' l)
  have hΦΩ : Φ y s * ((Φ y s)⁻¹ * entryDeriv (Φ y) s) = entryDeriv (Φ y) s :=
    Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hΦu)
  have hX : ∀ k : StepIx e (e j), (Matrix.mulVec f fun l => entryDeriv (Φ y) s l (σ k.1)) ∈
      push f (push (Φ y s) (std d)) (e j - 1) := by
    intro k
    refine ⟨_, ⟨fun a => ((Φ y s)⁻¹ * entryDeriv (Φ y) s) a (σ k.1), ?_, rfl⟩, ?_⟩
    · refine Submodule.mem_pi.mpr fun a ha => ?_
      have ha' : d a < e j - 1 := ha
      have h1 := k.2
      have h2 := hσ k.1
      have : d a < d (σ k.1) - 1 := by omega
      simp [hgr a (σ k.1) this]
    · simp only [Matrix.mulVecLin_apply]
      congr 1
      ext l
      have := congrFun (congrFun hΦΩ l) (σ k.1)
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hY : ∀ k : StepIx e (e j), (Matrix.mulVec f fun l => Φ y s l (σ k.1)) ∈
      push f (push (Φ y s) (std d)) (e j - 1) := by
    intro k
    refine ⟨_, ⟨Pi.single (σ k.1) 1, ?_, rfl⟩, ?_⟩
    · refine Submodule.mem_pi.mpr fun a ha => ?_
      have ha' : d a < e j - 1 := ha
      have h1 := k.2
      have h2 := hσ k.1
      have hne : a ≠ σ k.1 := by
        rintro rfl
        omega
      simp [Pi.single_eq_of_ne hne]
    · simp only [Matrix.mulVecLin_apply]
      congr 1
      ext l
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hD : (fun i' => deriv (fun t => satFrame f Φ e σ ρ v y t i' j) s) ∈
      push f (push (Φ y s) (std d)) (e j - 1) := by
    have hsum : (fun i' => deriv (fun t => satFrame f Φ e σ ρ v y t i' j) s) =
        ∑ k : StepIx e (e j), (c s k • (Matrix.mulVec f fun l => entryDeriv (Φ y) s l (σ k.1)) +
          deriv (fun t => c t k) s • (Matrix.mulVec f fun l => Φ y s l (σ k.1))) := by
      ext i'
      rw [hderiv i', Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      ring
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.add_mem _ (Submodule.smul_mem _ _ (hX k)) (Submodule.smul_mem _ _ (hY k))
  have hu := inv_mulVec_mem_std hsh hD
  have h0 := (Submodule.mem_pi.mp hu) i hij
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, entryDeriv] using h0

end Saturated

/-- **The saturated frame of a quotient step** (addendum, `prop:disks` (D5) and (M3); trcal,
the specialization of the Laurent flags). Let `Φ` be a uniformly bounded family of adapted
frames of a Griffiths transversal flag with degrees `d`, and `f y` a matrix constant in `s`
(in de Rham coordinates it may vary with the point, [M] 4840–4867). Choose columns
`σ` respecting the degrees and, for every step `p`, rows `ρ p`, such that on the punctured disc
* the image of the step `p` is spanned by the selected columns (rank of the full block),
* the selected minor of the step `p` is nonzero and dominates every minor of the same block
  (the graded minor; it follows from order tests with leading coefficients bounded below),
* the full selected determinant is at least `c₀ |s|^a`,
* fixed vectors `v j` projected to the step `e j` have determinant at least `c_v`.
Then a uniformly bounded family `Ψ` of frames shows the image flag on the punctured disc. At
`s = 0` its flag is the saturation: the values at `0` of the analytic sections lying in the
image flag near `0`. The graded minor of `Ψ⁻¹ f Φ` on `σ` is at least `c₁ |s|^a`. The constants
depend only on `r, C, K, c₀, c_v, a, v, m, n`, not on the point of `W`. -/
theorem saturate (W : Set α) (d : Fin m → ℤ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ)
    {r C : ℝ} (hr : 0 < r) (hΦ : FrameFamilyBounds W d Φ r C)
    (f : α → Matrix (Fin n) (Fin m) ℂ) (e : Fin n → ℤ) (σ : Fin n → Fin m)
    (hσ : ∀ j, d (σ j) = e j) (ρ : ∀ p, StepIx e p → Fin n)
    (v : Fin n → Fin n → ℂ) {K c₀ cv : ℝ} {a : ℕ} (hc₀ : 0 < c₀) (hcv : 0 < cv)
    (rank : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → ∀ p,
      (fullBlock (f y) Φ d p y s).rank ≤ Fintype.card (StepIx e p))
    (minor : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → ∀ p,
      ((stepBlock (f y) Φ e σ p y s).submatrix (ρ p) id).det ≠ 0 ∧
      ∀ τ : StepIx e p → Fin n, ‖((stepBlock (f y) Φ e σ p y s).submatrix τ id).det‖ ≤
        K * ‖((stepBlock (f y) Φ e σ p y s).submatrix (ρ p) id).det‖)
    (full : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r →
      c₀ * ‖s‖ ^ a ≤ ‖((f y * Φ y s).submatrix id σ).det‖)
    (lower : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r →
      cv ≤ ‖(Matrix.of fun i j => Matrix.mulVec (stepProj (f y) Φ e σ ρ (e j) y s) (v j) i).det‖) :
    ∃ r' C' c₁ : ℝ, 0 < r' ∧ r' ≤ r ∧ 0 < C' ∧ 0 < c₁ ∧
      ∃ Ψ : α → ℂ → Matrix (Fin n) (Fin n) ℂ, FrameFamilyBounds W e Ψ r' C' ∧
      (∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' → ∀ i j,
        Ψ y s i j = Matrix.mulVec (stepProj (f y) Φ e σ ρ (e j) y s) (v j) i) ∧
      (∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' →
        Shows (push (f y) (push (Φ y s) (std d))) e (Ψ y s)) ∧
      (∀ y ∈ W, ∀ p (x : Fin n → ℂ), x ∈ push (Ψ y 0) (std e) p ↔
        ∃ w : ℂ → Fin n → ℂ, AnalyticAt ℂ w 0 ∧
          (∀ᶠ s in 𝓝[≠] 0, w s ∈ push (f y) (push (Φ y s) (std d)) p) ∧ w 0 = x) ∧
      ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' →
        c₁ * ‖s‖ ^ a ≤ ‖(((Ψ y s)⁻¹ * f y * Φ y s).submatrix id σ).det‖ := by
  set V : ℝ := ∑ j, ∑ k, ‖v j k‖ with hVdef
  have hv : ∀ j k, ‖v j k‖ ≤ V := fun j k =>
    (Finset.single_le_sum (f := fun k => ‖v j k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, ‖v j k‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j))
  set B : ℝ := n * (K * V) with hBdef
  set B1 : ℝ := max B 1 with hB1def
  have hB1 : 0 < B1 := lt_max_of_lt_right one_pos
  set Ib : ℝ := (n.factorial : ℝ) * max B 1 ^ n / cv with hIbdef
  set Db : ℝ := B / (r / 2) with hDbdef
  set Lb : ℝ := (Fintype.card (Fin n) : ℝ) * (Ib * Db) with hLbdef
  set C' : ℝ := max B (max Ib (max Lb (max Db 1))) with hC'def
  have hBC : B ≤ C' := le_max_left _ _
  have hIC : Ib ≤ C' := le_max_of_le_right (le_max_left _ _)
  have hLC : Lb ≤ C' := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hDC : Db ≤ C' :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hC' : 0 < C' := lt_of_lt_of_le one_pos
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
  set c₁ : ℝ := c₀ / ((n.factorial : ℝ) * B1 ^ n) with hc₁def
  have hc₁ : 0 < c₁ := div_pos hc₀ (mul_pos (by positivity) (pow_pos hB1 n))
  -- the facts at one point of `W`
  have hΦd : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r → ∀ a b, DifferentiableAt ℂ (fun t => Φ y t a b) s :=
    fun y hy s hs => (hΦ y hy s hs).1
  have hbd : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r → ∀ i j,
      DifferentiableAt ℂ (fun t => satFrame (f y) Φ e σ ρ v y t i j) s ∧
        ‖satFrame (f y) Φ e σ ρ v y s i j‖ ≤ B :=
    fun y hy => satFrame_bound hr (hΦd y hy) (minor y hy) hv
  have hlow : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r → cv ≤ ‖(satFrame (f y) Φ e σ ρ v y s).det‖ :=
    fun y hy => satFrame_det hr (fun s hs i j => (hbd y hy s hs i j).1) (lower y hy)
  have hne : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r → (satFrame (f y) Φ e σ ρ v y s).det ≠ 0 := by
    intro y hy s hs h0
    have := hlow y hy s hs
    rw [h0, norm_zero] at this
    linarith
  have hshows : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r →
      Shows (push (f y) (push (Φ y s) (std d))) e (satFrame (f y) Φ e σ ρ v y s) :=
    fun y hy s hs hsr => satFrame_shows hσ hs (fun p => (minor y hy s hs hsr p).1)
      (rank y hy s hs hsr) (hne y hy s hsr)
  have hcau : ∀ y ∈ W, ∀ i j, (∀ s : ℂ, ‖s‖ < r / 2 →
      ‖deriv (fun t => satFrame (f y) Φ e σ ρ v y t i j) s‖ ≤ Db) ∧
      ∀ s : ℂ, ‖s‖ < r / 2 →
        ‖satFrame (f y) Φ e σ ρ v y s i j - satFrame (f y) Φ e σ ρ v y 0 i j‖ ≤ Db * ‖s‖ :=
    fun y hy i j => cauchy_half hr (fun s hs => (hbd y hy s hs i j).1)
      (fun s hs => (hbd y hy s hs i j).2)
  have hinv : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r → ∀ i j,
      ‖(satFrame (f y) Φ e σ ρ v y s)⁻¹ i j‖ ≤ Ib :=
    fun y hy s hs i j => norm_inv_le hcv (fun a b => (hbd y hy s hs a b).2) (hlow y hy s hs) i j
  have hgr : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r / 2 → ∀ i j, e i < e j - 1 →
      ((satFrame (f y) Φ e σ ρ v y s)⁻¹ * entryDeriv (satFrame (f y) Φ e σ ρ v y) s) i j = 0 := by
    have hoff : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → ∀ i j, e i < e j - 1 →
        ((satFrame (f y) Φ e σ ρ v y s)⁻¹ *
          entryDeriv (satFrame (f y) Φ e σ ρ v y) s) i j = 0 :=
      fun y hy s hs hsr i j hij => satFrame_griffiths hσ hs (hΦd y hy s hsr) (hΦ y hy s hsr).2.1
        (hΦ y hy s hsr).2.2.2.2.2.1 (hshows y hy s hs hsr) i j (minor y hy s hs hsr (e j)).1 hij
    intro y hy s hs i j hij
    by_cases h0 : s = 0
    · subst h0
      have hr0 : ‖(0 : ℂ)‖ < r := by simpa using hr
      refine eq_zero_of_punctured (g := fun t => ((satFrame (f y) Φ e σ ρ v y t)⁻¹ *
        entryDeriv (satFrame (f y) Φ e σ ρ v y) t) i j) ?_ ?_
      · have han : ∀ k, AnalyticAt ℂ (fun t => satFrame (f y) Φ e σ ρ v y t k j) 0 := fun k =>
          DifferentiableOn.analyticAt
            (fun t ht => (hbd y hy t (by simpa using ht) k j).1.differentiableWithinAt)
            (ball_mem_nhds 0 hr)
        simp only [Matrix.mul_apply]
        exact (DifferentiableAt.fun_sum fun k _ =>
          (differentiableAt_inv_entry (fun a b => (hbd y hy 0 hr0 a b).1) (hne y hy 0 hr0) i k).mul
            (han k).deriv.differentiableAt).continuousAt
      · have hball : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ ball (0 : ℂ) r :=
          nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
        filter_upwards [hball, self_mem_nhdsWithin] with t ht htne
        exact hoff y hy t (Set.mem_compl_singleton_iff.mp htne) (by simpa using ht) i j hij
    · exact hoff y hy s h0 (by linarith) i j hij
  refine ⟨r / 2, C', c₁, by positivity, by linarith, hC', hc₁,
    fun y => satFrame (f y) Φ e σ ρ v y, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy s hs
    have hsr : ‖s‖ < r := by linarith
    refine ⟨fun i j => (hbd y hy s hsr i j).1,
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hne y hy s hsr)),
      fun i j => (hbd y hy s hsr i j).2.trans hBC, fun i j => (hinv y hy s hsr i j).trans hIC,
      fun i j => ?_, hgr y hy s hs, fun i j => ?_⟩
    · exact (norm_mul_apply_le _ _ (hinv y hy s hsr) (fun k l => (hcau y hy k l).1 s hs) i j).trans
        hLC
    · exact ((hcau y hy i j).2 s hs).trans (mul_le_mul_of_nonneg_right hDC (norm_nonneg _))
  · intro y hy s hs _ i j
    show satFrame (f y) Φ e σ ρ v y s i j = _
    rw [satFrame_of_ne _ _ _ _ _ _ _ hs]
    rfl
  · exact fun y hy s hs hsr => hshows y hy s hs (by linarith)
  · intro y hy p x
    exact saturation_iff (F := fun s => push (f y) (push (Φ y s) (std d))) hr
      (fun s hs => fun i j => (hbd y hy s hs i j).1) (hne y hy 0 (by simpa using hr))
      (hshows y hy) p x
  · intro y hy s hs hsr
    have hsr' : ‖s‖ < r := by linarith
    have hsub : ((satFrame (f y) Φ e σ ρ v y s)⁻¹ * f y * Φ y s).submatrix id σ =
        (satFrame (f y) Φ e σ ρ v y s)⁻¹ * (f y * Φ y s).submatrix id σ := by
      rw [Matrix.mul_assoc]
      rfl
    have hD : ‖(satFrame (f y) Φ e σ ρ v y s).det‖ ≤ (n.factorial : ℝ) * B1 ^ n :=
      norm_det_le fun a b => (hbd y hy s hsr' a b).2.trans (le_max_left _ _)
    have hpos : 0 < ‖(satFrame (f y) Φ e σ ρ v y s).det‖ :=
      norm_pos_iff.mpr (hne y hy s hsr')
    rw [hsub, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_mul, norm_inv,
      ← div_eq_inv_mul, hc₁def, div_mul_eq_mul_div]
    exact div_le_div₀ (norm_nonneg _) (full y hy s hs hsr') hpos hD

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
