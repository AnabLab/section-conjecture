import SectionConjecture.LogBound.PlaneAnchor.WaistWinding
import SectionConjecture.LogBound.PlaneAnchor.NodalTurn

/-!
# Limits of marked waist readings

For trperiod, Lemma `lem:gen`, C2.13 of #2721. A tube can give a different
loop at every radius. A single column with constant numerator controls
the scale without having to make continuous choices of loops.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Filter Matrix
open scoped Topology

/-- Each row is an integral multiple of the reading on a positive rim.
Use a reference column to bound its norm from below and compare all
other columns by cross multiplication. -/
theorem waist_ratio {T K : Type} {l : Filter T} [l.NeBot]
    {f g : T → K → ℂ} {a b : K → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hf : ∀ k, Tendsto (fun t => f t k) l (𝓝 (a k)))
    (hg : ∀ k, Tendsto (fun t => g t k) l (𝓝 (c * b k)))
    (mult : ∀ᶠ t in l, ∃ n : ℤ, n ≠ 0 ∧ ∀ k, f t k = (n : ℂ) * g t k)
    (j : K) (one : b j = 1) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ k, a k = z * b k := by
  have base := hg j
  rw [one, mul_one] at base
  have le : ‖c‖ ≤ ‖a j‖ := by
    refine le_of_tendsto_of_tendsto base.norm (hf j).norm ?_
    filter_upwards [mult] with t ht
    obtain ⟨n, hn, h⟩ := ht
    rw [h, norm_mul, Complex.norm_intCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Int.one_le_abs hn)
  refine ⟨a j, norm_pos_iff.mp ((norm_pos_iff.mpr hc).trans_le le), fun k => ?_⟩
  have eq : a k * c = a j * (c * b k) := by
    refine tendsto_nhds_unique_of_eventuallyEq ((hf k).mul base) ((hf j).mul (hg k)) ?_
    filter_upwards [mult] with t ht
    obtain ⟨n, _, h⟩ := ht
    change f t k * g t j = f t j * g t k
    rw [h k, h j, mul_assoc, mul_assoc, mul_comm (g t k)]
  exact mul_right_cancel₀ hc (eq.trans (by rw [mul_comm c, mul_assoc]))

/-- Only the graph rows of the adapted period matrix see the logarithm. -/
theorem waist_untwist {G B : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (p : G → ℤ) (z : ℂ) (W : Matrix (G ⊕ B ⊕ G) (G ⊕ B ⊕ G) ℂ)
    (i : G) (j : G ⊕ B ⊕ G) :
    ((1 - z • (logRows B p).map (algebraMap ℚ ℂ)) * W) (.inl i) j = W (.inl i) j := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
  simp [logRows]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
