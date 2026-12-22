import SectionConjecture.AbelianVarieties.Local.Estimates

/-!
# Clearing the local addition denominator

After subtracting the linear part, the numerator vanishes on each
axis near the identity. It is therefore equal to its mixed difference
on a sufficiently small neighbourhood of the origin.
-/

open SAV Filter Topology
open scoped TensorProduct

namespace SectionConjecture.AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {R : Type} [CommRing R] [Algebra k R] {G : AbVar k}

open CategoryTheory
open scoped MonObj

variable {O : OriginChart G} {a x y : R →ₐ[k] L} {t : ℝ} {s : Finset R}

/-- A fixed lower bound on a denominator throughout one product
neighbourhood. -/
theorem lower_den (hs : Algebra.adjoin k (s : Set R) = ⊤)
    {d : R ⊗[k] R} (hd : pair a a d ≠ 0) :
    ∃ r c : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < c ∧
      ∀ x y : R →ₐ[k] L, Near s a x r → Near s a y r → c ≤ ‖pair x y d‖ := by
  obtain ⟨K, _, hK, _, h⟩ := pair_bounds a hs d
  have hpos := norm_pos_iff.mpr hd
  let c := ‖pair a a d‖ / 2
  have hc : 0 < c := by unfold c; positivity
  let r := min 1 (c / (K + 1))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := min_le_left _ _
  have hk : K * r ≤ c := by
    have hkr : r * (K + 1) ≤ c := (le_div_iff₀ (by positivity : 0 < K + 1)).mp (min_le_right _ _)
    nlinarith
  refine ⟨r, c, hr, hr', hc, fun x y hx hy => ?_⟩
  have hm := (h r hr.le hr' x y hx hy).1.trans hk
  have hn := norm_le_norm_sub_add (pair a a d) (pair x y d)
  rw [norm_sub_rev] at hn
  unfold c at *
  linarith

def addition (O : OriginChart G) : spec k (O.R ⊗[k] O.R) ⟶ G.sch :=
  addPlot (G := G) O.inclusion

theorem addition_at (O : OriginChart G) (x y : O.R →ₐ[k] L) :
    specMap (pair x y) ≫ addition O = Additive.toMul (O.toChart.point x + O.toChart.point y) :=
  addPlot_at (G := G) O.inclusion x y

abbrev Addition (O : OriginChart G) (L : Type) [NormedField L] [Algebra k L] :=
  Readout O (addition O) (pair (O.atZero L) (O.atZero L))

theorem addition_exists (O : OriginChart G) (L : Type) [NormedField L] [Algebra k L] :
    Nonempty (Addition O L) := by
  apply readout
  rw [addition_at, O.point_atZero, zero_add]

namespace Addition

variable (c : Addition O L)

theorem point_sum (x y : O.R →ₐ[k] L) (hn : pair x y c.den ≠ 0) :
    O.toChart.point (c.get (pair x y)) = O.toChart.point x + O.toChart.point y :=
  congrArg Additive.ofMul ((c.point _ hn).trans (addition_at O x y))

theorem right_zero (x : O.R →ₐ[k] L) (hn : pair x (O.atZero L) c.den ≠ 0) :
    c.get (pair x (O.atZero L)) = x := by
  apply O.toChart.point_injective
  rw [point_sum c _ _ hn, O.point_atZero, add_zero]

theorem left_zero (y : O.R →ₐ[k] L) (hn : pair (O.atZero L) y c.den ≠ 0) :
    c.get (pair (O.atZero L) y) = y := by
  apply O.toChart.point_injective
  rw [point_sum c _ _ hn, O.point_atZero, zero_add]

/-- The numerator of the deviation from addition in a regular function
with its value at the origin subtracted. -/
theorem numerator (r : O.R) :
    ∃ (n : ℕ) (v : O.R ⊗[k] O.R), ∀ x y : O.R →ₐ[k] L, pair x y c.den ≠ 0 →
      pair x y v = (c.get (pair x y) r - O.atZero L r -
        ((x r - O.atZero L r) + (y r - O.atZero L r))) * (pair x y c.den) ^ n := by
  obtain ⟨w, n, he⟩ := c.repr r
  let q : O.R ⊗[k] O.R := r ⊗ₜ[k] 1 + 1 ⊗ₜ[k] r - algebraMap k _ (O.origin r)
  refine ⟨n, w - q * c.den ^ n, fun x y hn => ?_⟩
  have hq : pair x y q = x r + y r - O.atZero L r := by
    simp only [q, map_add, map_sub, pair_tmul, map_one, one_mul, mul_one, AlgHom.commutes]
    rfl
  have hm := (eq_div_iff (pow_ne_zero n hn)).mp (he _ hn)
  rw [map_sub, map_mul, map_pow, hq, ← hm]
  ring

end Addition

end
end SectionConjecture.AV.Local
