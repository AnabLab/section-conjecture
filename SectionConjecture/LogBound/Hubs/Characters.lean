import SectionConjecture.LogBound.Hubs.Approximation

/-!
# Laurent monomials on the common unit torus

The unit monomials in the proof of Lemma 23.4 (`thm:actual`)
are uniformly 1-Lipschitz, independently of the exponents. A
common monomial clears any finite list of negative exponents,
without changing norms.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open UnitGrid IsUltrametricDist MvPolynomial

variable {p b : ℕ} [Fact p.Prime]

namespace Laurent

private theorem pair {u v x y : ℂ_[p]} {r : ℝ} (hu : ‖u‖ = 1) (hy : ‖y‖ = 1)
    (h : ‖u - v‖ ≤ r) (h' : ‖x - y‖ ≤ r) : ‖u*x - v*y‖ ≤ r := by
  rw [show u*x - v*y = u * (x-y) + (u-v) * y by ring]
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · simpa only [norm_mul, hu, one_mul] using h'
  · simpa only [norm_mul, hy, mul_one] using h

/-- Raising units to a natural power does not increase distances. -/
theorem pow_dist {x y : ℂ_[p]} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact pair (by simp [hx]) hy ih le_rfl

private theorem zpow_dist {x y : ℂ_[p]} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (n : ℤ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  cases n with
  | ofNat n => simpa using pow_dist hx hy n
  | negSucc n =>
    have h₁ : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ one_ne_zero)
    have h₂ : y ≠ 0 := norm_ne_zero_iff.mp (hy ▸ one_ne_zero)
    rw [zpow_negSucc, zpow_negSucc, inv_sub_inv (pow_ne_zero _ h₁) (pow_ne_zero _ h₂),
      norm_div, norm_mul, norm_pow, norm_pow, hx, hy, one_pow, one_mul,
      div_one, norm_sub_rev]
    exact pow_dist hx hy _

/-- A Laurent monomial on the unit torus. -/
def character (i : Fin b → ℤ) (x : Torus p b) : ℂ_[p] :=
  ∏ j, (x j).val ^ i j

@[simp] theorem norm_character (i : Fin b → ℤ) (x : Torus p b) : ‖character i x‖ = 1 := by
  simp [character, norm_prod, norm_zpow, fun j => (x j).property]

theorem character_dist (i : Fin b → ℤ) (x y : Torus p b) :
    ‖character i x - character i y‖ ≤ dist x y := by
  unfold character
  suffices h : ∀ t : Finset (Fin b),
      ‖(∏ j ∈ t, (x j).val ^ i j) - ∏ j ∈ t, (y j).val ^ i j‖ ≤ dist x y from h _
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    refine pair (by simp [norm_zpow, (x j).property])
      (by simp [norm_prod, norm_zpow, fun j => (y j).property]) ?_ ih
    have h := dist_le_pi_dist x y j
    rw [Subtype.dist_eq, dist_eq_norm] at h
    exact (zpow_dist (x j).property (y j).property _).trans h

/-- A single clearing monomial for a finite set of characters.
Its norm is one at every evaluation in the common domain. -/
theorem clear_denominators {ι : Type} (e : ι → Fin b → ℤ) (s : Finset ι) :
    ∃ (r : MvPolynomial (Fin b) ℂ_[p]) (F : ι → MvPolynomial (Fin b) ℂ_[p]),
      (∀ z : Torus p b, ‖eval (coords z) r‖ = 1) ∧
      ∀ (z : Torus p b) i, i ∈ s →
        eval (coords z) (F i) = eval (coords z) r * character (e i) z := by
  let N := s.sup fun i => Finset.univ.sup fun j => (e i j).natAbs
  refine ⟨∏ j, X j ^ N, fun i => ∏ j, X j ^ ((N : ℤ) + e i j).toNat, ?_, ?_⟩
  · intro z
    simp [coords, norm_prod, fun i => (z i).property]
  · intro z i hi
    simp only [character, eval_prod, map_pow, eval_X, coords, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hn : (e i j).natAbs ≤ N := by
      exact (Finset.le_sup (f := fun l => (e i l).natAbs) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun k => Finset.univ.sup fun l => (e k l).natAbs) hi)
    have hz : (z j).val ≠ 0 := norm_ne_zero_iff.mp (by rw [(z j).property]; exact one_ne_zero)
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ hz, zpow_natCast]

end Laurent

end
end SectionConjecture.LogBound.Hubs
