import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Complex.Basic

/-!
# The total node box over a radial segment is contractible

Part of the C2 curve construction for the log bound. The closed box in the total space of the
node `u * v = c * t ^ d` over the parameter segment `t ∈ [0, 1]` contracts to the origin
through the rescalings `(u, v, t) ↦ (λ ^ d * u, λ ^ d * v, λ ^ 2 * t)` for `λ` from `1` to `0`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

/-- The closed box in the total space over a radial parameter segment,
after a possible power base change. -/
def radial (c : ℂ) (d : ℕ) (a b : ℝ) : Set (ℂ × ℂ × ℝ) :=
  {p | ‖p.1‖ ≤ a ∧ ‖p.2.1‖ ≤ b ∧ p.2.2 ∈ Set.Icc (0:ℝ) 1 ∧
    p.1 * p.2.1 = c * (p.2.2 : ℂ)^d}

/-- Rescaling by `r ∈ [0, 1]` keeps a point in the box: both sides of the node equation
acquire the factor `r ^ (2 * d)`. -/
private lemma scale_mem {c : ℂ} {d : ℕ} {a b r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    {p : ℂ × ℂ × ℝ} (hp : p ∈ radial c d a b) :
    ((r : ℂ) ^ d * p.1, (r : ℂ) ^ d * p.2.1, r ^ 2 * p.2.2) ∈ radial c d a b := by
  obtain ⟨u, v, t⟩ := p
  obtain ⟨hu, hv, ⟨ht0, ht1⟩, huv⟩ := hp
  have hr : ‖(r : ℂ) ^ d‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_of_nonneg h0]
    exact pow_le_one₀ h0 h1
  refine ⟨?_, ?_, ⟨by positivity, ?_⟩, ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans hu
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans hv
  · calc r ^ 2 * t ≤ 1 * 1 := mul_le_mul (pow_le_one₀ h0 h1) ht1 ht0 zero_le_one
      _ = 1 := one_mul 1
  · dsimp only at huv ⊢
    push_cast
    linear_combination ((r : ℂ) ^ d) ^ 2 * huv

theorem radial_contractible (c : ℂ) {d : ℕ} (hd : 0 < d)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContractibleSpace (radial c d a b) := by
  have h0 : ((0 : ℂ), (0 : ℂ), (0 : ℝ)) ∈ radial c d a b :=
    ⟨by simpa using ha.le, by simpa using hb.le, ⟨le_rfl, zero_le_one⟩, by
      simp [zero_pow hd.ne']⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨_, h0⟩, ⟨{
    toFun := fun q => ⟨_, scale_mem (sub_nonneg.mpr q.1.2.2) (sub_le_self _ q.1.2.1) q.2.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun p => by ext <;> simp
    map_one_left := fun p => by ext <;> simp [zero_pow hd.ne'] }⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Node
