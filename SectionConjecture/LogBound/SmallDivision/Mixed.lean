import SectionConjecture.AbelianVarieties.Local.Existence

/-!
# Translation by a small point

For the local divisions in §12 (`sec:oneb5`) we need an estimate in
the second point, uniform as the first varies over a fixed ball. The
two radii need not be comparable from below.
-/

open SAV Filter Topology
open scoped TensorProduct

namespace SectionConjecture.LogBound.SmallDivision

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G}

private theorem mixed {R : Type} [CommRing R] [Algebra k R]
    (a : R →ₐ[k] L) {s : Finset R} (hs : Algebra.adjoin k (s : Set R) = ⊤)
    (v : R ⊗[k] R) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ u t : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ t → t ≤ 1 → ∀ x y,
      Near s a x u → Near s a y t →
      ‖pair x y v - pair x a v - pair a y v + pair a a v‖ ≤ H * (u * t) := by
  induction v using TensorProduct.inductionOn with
  | tmul r q =>
    obtain ⟨K, hK, hk⟩ := regular_bound a hs r
    obtain ⟨J, hJ, hj⟩ := regular_bound a hs q
    refine ⟨K * J, by positivity, fun u t hu hu' ht ht' x y hx hy => ?_⟩
    simp only [pair_tmul]
    rw [show x r * y q - x r * a q - a r * y q + a r * a q = (x r - a r) * (y q - a q) by ring,
      norm_mul, mul_mul_mul_comm K]
    exact mul_le_mul (hk u hu hu' x hx) (hj t ht ht' y hy) (norm_nonneg _) (by positivity)
  | add r q ih ih' =>
    obtain ⟨K, hK, hk⟩ := ih
    obtain ⟨J, hJ, hj⟩ := ih'
    refine ⟨K + J, by positivity, fun u t hu hu' ht ht' x y hx hy => ?_⟩
    simp only [map_add, add_mul]
    rw [add_sub_add_comm, add_sub_add_comm, add_add_add_comm]
    exact (norm_add_le _ _).trans (add_le_add
      (hk u t hu hu' ht ht' x y hx hy) (hj u t hu hu' ht ht' x y hx hy))

/-- Estimate for the deviation from linear translation with the two
radii independent. -/
theorem deviation (A : Addition O L) {s : Finset O.R}
    (hs : Algebra.adjoin k (s : Set O.R) = ⊤) {r c : ℝ} (hr : r ≤ 1) (hc : 0 < c)
    (hl : ∀ x y, Near s (O.atZero L) x r → Near s (O.atZero L) y r → c ≤ ‖pair x y A.den‖)
    (a : O.R) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ u t : ℝ, 0 ≤ u → u ≤ r → 0 ≤ t → t ≤ r → ∀ x y,
      Near s (O.atZero L) x u → Near s (O.atZero L) y t →
      ‖A.get (pair x y) a - x a - (y a - O.atZero L a)‖ ≤ H * (u * t) := by
  let b := O.atZero L
  obtain ⟨n, v, hv⟩ := A.numerator a
  obtain ⟨H, hH, hm⟩ := mixed b hs v
  refine ⟨H / c ^ n, by positivity, fun u t hu hu' ht ht' x y hx hy => ?_⟩
  have hb := Near.refl s b (ht.trans ht')
  have hd := hl x y (hx.mono hu') (hy.mono ht')
  have hxy := norm_pos_iff.mp (hc.trans_le hd)
  have hxb := norm_pos_iff.mp (hc.trans_le (hl x b (hx.mono hu') hb))
  have hby := norm_pos_iff.mp (hc.trans_le (hl b y hb (hy.mono ht')))
  have h₁ : pair x b v = 0 := by
    rw [hv _ _ hxb, A.right_zero _ hxb]
    simp [b]
  have h₂ : pair b y v = 0 := by
    rw [hv _ _ hby, A.left_zero _ hby]
    simp [b]
  have h₃ : pair b b v = 0 := by
    rw [hv _ _ A.nonzero, A.left_zero _ A.nonzero]
    simp
  have h := hm u t hu (hu'.trans hr) ht (ht'.trans hr) x y hx hy
  rw [h₁, h₂, h₃, sub_zero, sub_zero, add_zero, hv _ _ hxy, norm_mul, norm_pow,
    ← sub_sub, sub_sub_sub_cancel_right] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < c ^ n)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hd n) (norm_nonneg _)).trans h

/-- Each regular coordinate of a translate changes at most linearly
in the radius of the translating point. -/
theorem translation (A : Addition O L) {s : Finset O.R}
    (hs : Algebra.adjoin k (s : Set O.R) = ⊤) {r c : ℝ} (hr : r ≤ 1) (hc : 0 < c)
    (hl : ∀ x y, Near s (O.atZero L) x r → Near s (O.atZero L) y r → c ≤ ‖pair x y A.den‖)
    (a : O.R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → t ≤ r → ∀ x y,
      Near s (O.atZero L) x r → Near s (O.atZero L) y t →
      ‖A.get (pair x y) a - x a‖ ≤ K * t := by
  obtain ⟨H, hH, h⟩ := deviation A hs hr hc hl a
  obtain ⟨J, hJ, hj⟩ := regular_bound (O.atZero L) hs a
  refine ⟨H + J, by positivity, fun t ht ht' x y hx hy => ?_⟩
  have hg := h r t (ht.trans ht') le_rfl ht ht' x y hx hy
  rw [add_mul]
  exact (norm_le_norm_sub_add _ (y a - O.atZero L a)).trans (add_le_add
    (hg.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht hr) hH))
    (hj t ht (ht'.trans hr) y hy))

end
end SectionConjecture.LogBound.SmallDivision
