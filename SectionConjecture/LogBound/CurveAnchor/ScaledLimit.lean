import SectionConjecture.LogBound.CurveAnchor.Comparison

/-!
# Dividing periods by the given logarithm

When the logarithm tends to the upper end, its reciprocal tends to
zero. The limit after division by the logarithm is unaffected by a
convergent correction. Apply this on both sides of the Hom, retaining
the fixed marking changes. This gives growth of order two also for
the inverse period matrix.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LegendreTest

open OAI.NumberTheory.Transcendence Groups
open OAI.AlgebraicGeometry.ZilberPink Coefficients
open Filter Matrix Asymptotics CurveAnchor
open scoped Topology Matrix.Norms.Elementwise Kronecker

variable {α n : Type} [Fintype n] [DecidableEq n] {l : Filter α} {z : α → ℂ}

theorem escapes (hz : Tendsto z l high) : Tendsto (fun i => ‖z i‖) l atTop :=
  tendsto_atTop_mono (fun _ => Complex.im_le_norm _) (tendsto_comap_iff.mp hz)

omit [DecidableEq n] in
private theorem mul_limit {A B : α → Matrix n n ℂ} {a b : Matrix n n ℂ}
    (h : Tendsto A l (𝓝 a)) (k : Tendsto B l (𝓝 b)) :
    Tendsto (fun i => A i * B i) l (𝓝 (a * b)) := by
  have c : Continuous (fun p : Matrix n n ℂ × Matrix n n ℂ => p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hc := (c.tendsto (a,b)).comp (h.prodMk_nhds k)
  exact hc

/-- A fixed marking change and a convergent correction of the
logarithm leave a simple pole, both for the matrix and its inverse. -/
theorem scaled_period (P : α → GL n ℂ) (B : GL n ℂ)
    (N : Matrix n n ℂ) (hn : N * N = 0) (G : α → Matrix n n ℂ) {C : GL n ℂ}
    (hg : Tendsto G l (𝓝 C.val)) (hz : Tendsto z l high) {u : α → ℂ} {d : ℂ}
    (hu : Tendsto u l (𝓝 d))
    (he : ∀ᶠ i in l, (B * P i).val = (1 + (z i + u i) • N) * G i) :
    (∃ M, Tendsto (fun i => (z i)⁻¹ • (P i).val) l (𝓝 M)) ∧
    (∃ M, Tendsto (fun i => (z i)⁻¹ • (P i)⁻¹.val) l (𝓝 M)) := by
  have hi : Tendsto (fun i => (z i)⁻¹) l (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp (escapes hz))
  have hc : Tendsto (fun i => (z i)⁻¹ * (z i + u i)) l (𝓝 1) := by
    have k := tendsto_const_nhds (x := (1 : ℂ)) |>.add (hi.mul hu)
    rw [zero_mul, add_zero] at k
    refine k.congr' ?_
    filter_upwards [(escapes hz).eventually (eventually_gt_atTop 0)] with i h
    rw [mul_add, inv_mul_cancel₀ (norm_pos_iff.mp h)]
  have pos := (hi.smul_const (1 : Matrix n n ℂ)).add (hc.smul_const N)
  have neg := (hi.smul_const (1 : Matrix n n ℂ)).sub (hc.smul_const N)
  have ci := continuousAt_matrix_inv C.val (by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv by funext; simp]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp C.isUnit).ne_zero)
  constructor
  · refine ⟨_, (mul_limit (tendsto_const_nhds (x := B⁻¹.val)) (mul_limit pos hg)).congr' ?_⟩
    filter_upwards [he] with i h
    rw [mul_smul, ← smul_add, Matrix.smul_mul, ← h, Matrix.mul_smul]
    simp
  · refine ⟨_, (mul_limit (mul_limit (ci.tendsto.comp hg) neg)
      (tendsto_const_nhds (x := B.val))).congr' ?_⟩
    filter_upwards [he] with i h
    change ((G i)⁻¹ * _ * _) = _
    rw [mul_smul, ← smul_sub, Matrix.mul_smul, ← invert_log N hn _ _ _ h, Matrix.smul_mul]
    simp

variable {A B : α → Matrix n n ℂ}

omit [DecidableEq n] in
/-- The Hom matrix has a finite limit after division by the square. -/
theorem hom_bound (hz : Tendsto z l high)
    (ha : ∃ a, Tendsto (fun i => (z i)⁻¹ • A i) l (𝓝 a))
    (hb : ∃ b, Tendsto (fun i => (z i)⁻¹ • B i) l (𝓝 b)) :
    (fun i => A i ⊗ₖ (B i)ᵀ) =O[l] (fun i => (1 + ‖z i‖)^2) := by
  obtain ⟨a,h⟩ := ha
  obtain ⟨b,k⟩ := hb
  have c : Continuous (fun p : Matrix n n ℂ × Matrix n n ℂ => p.1 ⊗ₖ p.2ᵀ) :=
    continuous_matrix fun i j => (continuous_fst.matrix_elem i.1 j.1).mul
      (continuous_snd.matrix_elem j.2 i.2)
  have ht : Tendsto (fun i => ((z i)⁻¹ ^ 2) • (A i ⊗ₖ (B i)ᵀ)) l (𝓝 (a ⊗ₖ bᵀ)) := by
    refine ((c.tendsto (a,b)).comp (h.prodMk_nhds k)).congr fun i => ?_
    ext x y
    simp [kroneckerMap_apply, pow_two]
    ring
  obtain ⟨K,hK,bound⟩ := (ht.isBigO_one ℝ).exists_pos
  refine IsBigO.of_bound K ?_
  filter_upwards [bound.bound, (escapes hz).eventually (eventually_gt_atTop 0)] with i hi h
  rw [norm_smul, norm_pow, norm_inv, inv_pow, norm_one, mul_one,
    inv_mul_le_iff₀ (by positivity)] at hi
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm K]
  exact hi.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.le (le_add_of_nonneg_left zero_le_one) _) hK.le)

end SectionConjecture.LogBound.LegendreTest
