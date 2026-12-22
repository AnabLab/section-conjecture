import OAI.NumberTheory.Transcendence.Shared.TatePrincipal
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Extracting the marked square root in Lemma C.1 (`lem:onedisk`)

Draft `trradius.tex`, lines 71–90. Only the case ℓ = 2 is used for the
binary central layers. Work after rescaling a closed disk to radius
one. The admissible radius shrinks by |4| independently of the number
of characters. Specifying the constant term retains the marking.

The unit criterion at the pin is `PowerSeries.Tate.highest_of_isUnit`.
The target is a root in the restricted algebra, including convergence
up to the stated radius.
-/

open PowerSeries

namespace SectionConjecture.LogBound.Radii

/-- In a complete ultrametric normed algebra over a field of characteristic
zero, `2 • u + u ^ 2 = h` has a solution `u` of norm at most `‖h‖ / ‖2‖` as
soon as `‖h‖ < ‖4‖`. It is the fixed point of the contraction
`u ↦ 2⁻¹ • (h - u ^ 2)` on the closed ball of radius `‖h‖ / ‖2‖`. -/
theorem exists_two_smul_add_sq {K E : Type*} [NormedField K] [CharZero K]
    [NormedCommRing E] [NormedAlgebra K E] [IsUltrametricDist E] [CompleteSpace E]
    (h : E) (hh : ‖h‖ < ‖(4 : K)‖) :
    ∃ u : E, ‖u‖ ≤ ‖h‖ / ‖(2 : K)‖ ∧ (2 : K) • u + u ^ 2 = h := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h2n : 0 < ‖(2 : K)‖ := norm_pos_iff.mpr h2
  have h4 : ‖(4 : K)‖ = ‖(2 : K)‖ * ‖(2 : K)‖ := by
    rw [← norm_mul]; norm_num
  have h4n : 0 < ‖(4 : K)‖ := h4 ▸ mul_pos h2n h2n
  set ρ : ℝ := ‖h‖ / ‖(2 : K)‖ with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (norm_nonneg _) h2n.le
  have h2ρ : ‖(2 : K)‖ * ρ = ‖h‖ := mul_div_cancel₀ _ h2n.ne'
  have hq : ‖h‖ / ‖(4 : K)‖ < 1 := (div_lt_one h4n).mpr hh
  have hq0 : 0 ≤ ‖h‖ / ‖(4 : K)‖ := div_nonneg (norm_nonneg _) h4n.le
  have hρρ : ρ * ρ = ‖h‖ * (‖h‖ / ‖(4 : K)‖) := by
    rw [hρ, h4]; field_simp
  have hρsq : ρ * ρ ≤ ‖h‖ := by
    rw [hρρ]; exact mul_le_of_le_one_right (norm_nonneg _) hq.le
  let T : E → E := fun u => (2 : K)⁻¹ • (h - u ^ 2)
  have hT : Set.MapsTo T (Metric.closedBall 0 ρ) (Metric.closedBall 0 ρ) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    simp only [T, norm_smul, norm_inv]
    rw [inv_mul_le_iff₀ h2n, h2ρ]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_neg]
    refine (norm_pow_le' u two_pos).trans ?_
    rw [sq]
    exact (mul_le_mul hu hu (norm_nonneg _) hρ0).trans hρsq
  let q : NNReal := ⟨‖h‖ / ‖(4 : K)‖, hq0⟩
  have hTc : ContractingWith q (hT.restrict T _ _) := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simp only [Set.MapsTo.val_restrict_apply]
    have hx : ‖(x : E)‖ ≤ ρ := by
      have := x.2; rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hy : ‖(y : E)‖ ≤ ρ := by
      have := y.2; rwa [Metric.mem_closedBall, dist_zero_right] at this
    have e : T x - T y = (2 : K)⁻¹ • (((y : E) + x) * ((y : E) - x)) := by
      simp only [T]; rw [← smul_sub]; congr 1; ring
    rw [e, norm_smul, norm_inv]
    have hsum : ‖(y : E) + x‖ ≤ ρ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy hx)
    calc ‖(2 : K)‖⁻¹ * ‖((y : E) + x) * ((y : E) - x)‖
        ≤ ‖(2 : K)‖⁻¹ * (ρ * ‖(x : E) - y‖) := by
          gcongr
          rw [norm_sub_rev]
          exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))
      _ = q * ‖(x : E) - y‖ := by
          rw [show (q : ℝ) = ‖h‖ / ‖(4 : K)‖ from rfl, h4]
          generalize ‖(x : E) - y‖ = t
          rw [hρ]
          field_simp
  obtain ⟨u, hu, hfix, -⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hT hTc (x := 0) (by simp [hρ0]) (edist_ne_top _ _)
  refine ⟨u, by simpa using hu, ?_⟩
  have hfix' : (2 : K)⁻¹ • (h - u ^ 2) = u := hfix
  have e : (2 : K) • u = h - u ^ 2 := by
    conv_lhs => rw [← hfix']
    rw [smul_smul, mul_inv_cancel₀ h2, one_smul]
  rw [e, sub_add_cancel]

/-- A prescribed square root at the centre extends uniquely on every
closed disk of radius at most |4|. -/
theorem unitSquare {K : Type} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]
    {s : ℝ} [Fact (0 < s)] (hs : s ≤ 1) (hfour : s ≤ ‖(4 : K)‖)
    (f : Tate K 1) (hf : IsUnit f) (z : K) (hz : z ^ 2 = constantCoeff (Tate.forget f)) :
    ∃! g : Tate K s, g ^ 2 = Tate.restrict hs f ∧ constantCoeff (Tate.forget g) = z := by
  have hi := Tate.highest_of_isUnit hf
  have hfpos : 0 < ‖f‖ := hi.pos
  have hshift : ‖Tate.shift 1 f‖ < ‖f‖ := hi.shift_lt
  have hna : ‖constantCoeff (Tate.forget f)‖ = ‖f‖ := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact hi.1
  set a₀ := constantCoeff (Tate.forget f) with ha₀
  have ha0 : a₀ ≠ 0 := norm_pos_iff.mp (hna ▸ hfpos)
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact ha0 (by rw [← hz]; ring)
  -- The normalized tail `h = f / a₀ - 1`, restricted to radius `s`.
  let h : Tate K s := a₀⁻¹ • (Tate.restrict hs (Tate.shift 1 f) * Tate.var)
  have hvar : Tate.restrict hs (Tate.var : Tate K 1) = Tate.var :=
    Tate.forget_injective (by simp)
  have hF : Tate.restrict hs f = a₀ • (1 + h) := by
    conv_lhs => rw [← Tate.constant_add_shift_mul_var f]
    rw [map_add, map_mul, AlgHom.commutes, hvar, smul_add, smul_smul, mul_inv_cancel₀ ha0,
      one_smul, Algebra.algebraMap_eq_smul_one]
  have hhn : ‖h‖ < s := by
    calc ‖h‖ ≤ ‖a₀‖⁻¹ * (‖Tate.shift 1 f‖ * s) := by
          simp only [h, norm_smul, norm_inv]
          gcongr
          refine (norm_mul_le _ _).trans ?_
          rw [Tate.norm_var]
          exact mul_le_mul_of_nonneg_right (Tate.norm_restrict_le hs _) (Fact.out : 0 < s).le
      _ < 1 * s := by
          rw [← mul_assoc, hna]
          gcongr
          · exact Fact.out
          · rw [inv_mul_lt_iff₀ hfpos, mul_one]; exact hshift
      _ = s := one_mul s
  obtain ⟨u, hu, hsq⟩ := exists_two_smul_add_sq (K := K) h (hhn.trans_le hfour)
  have hc0 : constantCoeff (Tate.forget h) = 0 := by
    simp [h]
  have hu0 : constantCoeff (Tate.forget u) = 0 := by
    rw [two_smul] at hsq
    have e := congrArg (fun v => constantCoeff (Tate.forget v)) hsq
    simp only [map_add, map_pow, hc0] at e
    have h2n : 0 < ‖(2 : K)‖ := norm_pos_iff.mpr two_ne_zero
    have hcn : ‖constantCoeff (Tate.forget u)‖ < ‖(2 : K)‖ := by
      calc ‖constantCoeff (Tate.forget u)‖ ≤ ‖u‖ := by
            simpa using Tate.coeff_le u 0
        _ ≤ ‖h‖ / ‖(2 : K)‖ := hu
        _ < ‖(4 : K)‖ / ‖(2 : K)‖ := by gcongr; exact hhn.trans_le hfour
        _ = ‖(2 : K)‖ := by
          rw [show (4 : K) = 2 * 2 by norm_num, norm_mul, mul_div_cancel_right₀ _ h2n.ne']
    have hm : constantCoeff (Tate.forget u) * (2 + constantCoeff (Tate.forget u)) = 0 := by
      linear_combination e
    rcases mul_eq_zero.mp hm with hm | hm
    · exact hm
    · exfalso
      rw [show constantCoeff (Tate.forget u) = -2 by linear_combination hm, norm_neg] at hcn
      exact lt_irrefl _ hcn
  have hgsq : (z • (1 + u)) ^ 2 = Tate.restrict hs f := by
    rw [smul_pow, hz, hF]
    congr 1
    rw [← hsq, two_smul]
    ring
  have hg0 : constantCoeff (Tate.forget (z • (1 + u))) = z := by
    simp [hu0]
  refine ⟨z • (1 + u), ⟨hgsq, hg0⟩, ?_⟩
  rintro g ⟨hg, hg0'⟩
  have hprod : (g - z • (1 + u)) * (g + z • (1 + u)) = 0 := by
    rw [show (g - z • (1 + u)) * (g + z • (1 + u)) = g ^ 2 - (z • (1 + u)) ^ 2 by ring,
      hg, hgsq, sub_self]
  rcases mul_eq_zero.mp hprod with hp | hp
  · exact sub_eq_zero.mp hp
  · exfalso
    have e := congrArg (fun v => constantCoeff (Tate.forget v)) hp
    simp only [map_add, hg0, hg0', map_zero] at e
    have : (2 : K) * z = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h2 | h2
    · exact two_ne_zero h2
    · exact hz0 h2

end SectionConjecture.LogBound.Radii
