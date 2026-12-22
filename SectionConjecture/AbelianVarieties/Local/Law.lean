import SectionConjecture.AbelianVarieties.Local.Addition

/-!
# A uniform quadratic estimate for the local group law

The radius and constant are independent of the two inputs once a
finite generating system of the coordinate ring has been fixed.
-/

open SAV Filter Topology
open scoped TensorProduct

namespace SectionConjecture.AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {R : Type} [CommRing R] [Algebra k R] {G : AbVar k}

variable {O : OriginChart G} {s : Finset O.R} {x y : O.R →ₐ[k] L} {t r c : ℝ}

/-- The error estimate for one coordinate on the fixed neighbourhood
where the denominator is uniformly separated from zero. -/
theorem Addition.bound (F : Addition O L) (hs : Algebra.adjoin k (s : Set O.R) = ⊤)
    (hr : r ≤ 1) (hc : 0 < c)
    (hl : ∀ x y, Near s (O.atZero L) x r → Near s (O.atZero L) y r → c ≤ ‖pair x y F.den‖)
    (a : O.R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → t ≤ r → ∀ x y,
      Near s (O.atZero L) x t → Near s (O.atZero L) y t →
      ‖F.get (pair x y) a - O.atZero L a -
        ((x a - O.atZero L a) + (y a - O.atZero L a))‖ ≤ K * t ^ 2 := by
  let b := O.atZero L
  obtain ⟨n, v, hv⟩ := F.numerator a
  obtain ⟨_, H, _, hH, hm⟩ := pair_bounds b hs v
  refine ⟨H / c ^ n, by positivity, fun t ht ht' x y hx hy => ?_⟩
  have hb := Near.refl s b (ht.trans ht')
  have hd := hl x y (hx.mono ht') (hy.mono ht')
  have hxy := norm_pos_iff.mp (hc.trans_le hd)
  have hxb := norm_pos_iff.mp (hc.trans_le (hl x b (hx.mono ht') hb))
  have hby := norm_pos_iff.mp (hc.trans_le (hl b y hb (hy.mono ht')))
  have h₁ : pair x b v = 0 := by
    rw [hv _ _ hxb, F.right_zero _ hxb]
    simp [b]
  have h₂ : pair b y v = 0 := by
    rw [hv _ _ hby, F.left_zero _ hby]
    simp [b]
  have h₃ : pair b b v = 0 := by
    rw [hv _ _ F.nonzero, F.left_zero _ F.nonzero]
    simp
  have h := (hm t ht (ht'.trans hr) x y hx hy).2
  rw [h₁, h₂, h₃, sub_zero, sub_zero, add_zero, hv _ _ hxy, norm_mul, norm_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < c ^ n)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hd n) (norm_nonneg _)).trans h

/-- A concrete addition estimate for every member of the coordinate
list, on one fixed ball. -/
structure Law (O : OriginChart G) (L : Type) [NormedField L] [Algebra k L] (s : Finset O.R) where
  radius : ℝ
  K : ℝ
  pos : 0 < radius
  nonneg : 0 ≤ K
  add : ∀ t : ℝ, 0 ≤ t → t ≤ radius → ∀ x y,
    Near s (O.atZero L) x t → Near s (O.atZero L) y t →
    ∃ z : O.R →ₐ[k] L, O.toChart.point z = O.toChart.point x + O.toChart.point y ∧
      ∀ a ∈ s, ‖z a - O.atZero L a - ((x a - O.atZero L a) + (y a - O.atZero L a))‖ ≤ K * t ^ 2

/-- The quadratic law on any finite set of generators. -/
theorem law (O : OriginChart G) (L : Type) [NormedField L] [Algebra k L]
    {s : Finset O.R} (hs : Algebra.adjoin k (s : Set O.R) = ⊤) : Nonempty (Law O L s) := by
  obtain ⟨F⟩ := addition_exists O L
  obtain ⟨r, c, hr, hr', hc, hl⟩ := lower_den hs F.nonzero
  choose K hk h using F.bound hs hr' hc hl
  refine ⟨⟨r, ∑ a ∈ s, K a, hr, Finset.sum_nonneg (fun a _ => hk a), ?_⟩⟩
  intro t ht ht' x y hx hy
  have hn := norm_pos_iff.mp (hc.trans_le (hl x y (hx.mono ht') (hy.mono ht')))
  refine ⟨F.get (pair x y), F.point_sum _ _ hn, fun a ha => ?_⟩
  exact (h a t ht ht' x y hx hy).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := K) (fun b _ => hk b) ha) (sq_nonneg _))

end
end SectionConjecture.AV.Local
