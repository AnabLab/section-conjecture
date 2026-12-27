import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration

/-!
# Period comparison after projecting the residue

For a Hom of two systems with square-zero residues the coinvariant
projection moves left multiplication by one residue to right
multiplication by the other. The two logarithms then occur only in
their difference.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

variable {n m F : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  (Q : Matrix n m ℂ →ₗ[ℂ] F) (N : Matrix n n ℂ) (M : Matrix m m ℂ)

/-- Project the logarithmic factors at finite parameter. This is an
identity before taking a limit, so neither argument has to be bounded. -/
theorem project_log (hn : N * N = 0)
    (h : ∀ Z, Q (N * Z) = Q (Z * M)) (Z : Matrix n m ℂ) (z w : ℂ) :
    Q ((1 + z • N) * Z * (1 - w • M)) = Q Z + (z - w) • Q (N * Z) := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, map_sub, map_smul, ← h,
    ← Matrix.mul_assoc N, Matrix.mul_add N, Matrix.mul_smul, hn,
    smul_zero, Matrix.mul_one, add_zero, Matrix.add_mul, Matrix.one_mul,
    Matrix.smul_mul, map_add, map_smul, sub_smul, add_sub_assoc]

/-- Compute the projected comparison from the regular factors and the
limiting difference of logarithms. -/
theorem projected_limit (hn : N * N = 0)
    (h : ∀ Z, Q (N * Z) = Q (Z * M)) {α : Type} {l : Filter α}
    (Z : α → Matrix n m ℂ) (z w : α → ℂ) {Z₀ : Matrix n m ℂ} {d : ℂ}
    (hz : Tendsto Z l (𝓝 Z₀)) (hd : Tendsto (fun i => z i - w i) l (𝓝 d)) :
    Tendsto (fun i => Q ((1 + z i • N) * Z i * (1 - w i • M))) l
      (𝓝 (Q Z₀ + d • Q (N * Z₀))) := by
  simp_rw [project_log Q N M hn h]
  have c := Q.continuous_of_finiteDimensional
  exact (c.continuousAt.tendsto.comp hz).add
    (hd.smul (c.continuousAt.tendsto.comp (((continuous_const (y := N)).matrix_mul continuous_id).continuousAt.tendsto.comp hz)))

/-- For a matrix with a simple logarithmic pole the inverse uses the
opposite logarithm in reverse order. -/
theorem invert_log (hn : N * N = 0)
    (A : GL n ℂ) (G : Matrix n n ℂ) (z : ℂ)
    (ha : A.val = (1 + z • N) * G) :
    A⁻¹.val = G⁻¹ * (1 - z • N) := by
  have h : (1 + z • N) * (1 - z • N) = 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, hn, smul_zero, smul_zero, add_zero, add_sub_cancel_right]
  have u : IsUnit G.det := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
    rw [ha, Matrix.det_mul] at hu
    exact isUnit_of_mul_isUnit_right hu
  apply A.mul_right_inj.mp
  rw [Units.mul_inv, ← Matrix.mul_assoc, ha, Matrix.mul_assoc _ G,
    Matrix.mul_nonsing_inv _ u, Matrix.mul_one, h]

/-- Read any matrix in the Hom from its two corrected period frames.
Only the regular factors need individual limits. -/
theorem hom_limit (hn : N * N = 0) (hm : M * M = 0)
    (h : ∀ Z, Q (N * Z) = Q (Z * M)) {α : Type} {l : Filter α}
    (P : α → GL n ℂ) (R : α → GL m ℂ)
    (G : α → Matrix n n ℂ) (H : α → Matrix m m ℂ)
    (z w : α → ℂ) {G₀ : Matrix n n ℂ} {H₀ : Matrix m m ℂ} {d : ℂ}
    (hp : ∀ᶠ i in l, (P i).val = (1 + z i • N) * G i)
    (hr : ∀ᶠ i in l, (R i).val = (1 + w i • M) * H i)
    (hg : Tendsto G l (𝓝 G₀)) (hh : Tendsto H l (𝓝 H₀)) (hu : IsUnit H₀)
    (hd : Tendsto (fun i => z i - w i) l (𝓝 d)) (X : Matrix n m ℂ) :
    let Z₀ := G₀ * X * H₀⁻¹
    Tendsto (fun i => Q ((P i).val * X * (R i)⁻¹.val)) l
      (𝓝 (Q Z₀ + d • Q (N * Z₀))) := by
  have ci := continuousAt_matrix_inv H₀ (by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv by funext; simp]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero)
  have hl : Tendsto (fun i => G i * X * (H i)⁻¹) l (𝓝 (G₀ * X * H₀⁻¹)) := by
    have c : Continuous (fun p : Matrix n n ℂ × Matrix m m ℂ => p.1 * X * p.2) :=
      (continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd
    have hp := hg.prodMk_nhds (ci.tendsto.comp hh)
    have hr := (c.tendsto (G₀, H₀⁻¹)).comp hp
    exact hr
  refine (projected_limit Q N M hn h _ z w hl hd).congr' ?_
  filter_upwards [hp, hr] with i hi hj
  simp only [hi, invert_log M hm _ _ _ hj, Matrix.mul_assoc]

end SectionConjecture.LogBound.CurveAnchor
