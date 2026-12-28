import SectionConjecture.LogBound.TorusExpansion.RecenterPartial
import SectionConjecture.LogBound.TorusExpansion.BranchSamples
import SectionConjecture.Foundations.MvPowerSeriesPoincare

/-!
# The analytic differential at a retained sample

The logarithm and its formal partials converge on the same open
polydisc. Recenter the derivative on that disc, after applying the
coefficient embedding used by the marked sample.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open OAI.NumberTheory.RankCircuits.EC MvPowerSeries

private theorem pow_gap {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    (n + 1 : ℝ) * a ^ n * (b - a) ≤ b ^ (n + 1) - a ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hab.le (n + 1))
      (sub_nonneg.mpr hab.le)
    push_cast
    rw [pow_succ b (n + 1), pow_succ a (n + 1)]
    have e : a ^ (n + 1) = a ^ n * a := pow_succ _ _
    rw [e] at h ih ⊢
    linarith only [mul_le_mul_of_nonneg_right ih ha.le, h]

variable {ι : Type} [Finite ι] {w : World} {r : ι → ℝ}
    {F : MvPowerSeries ι ℂ}

private theorem weight_bound {s t : ι → ℝ} (hs : ∀ j, 0 < s j) (hst : ∀ j, s j < t j)
    (d : ι →₀ ℕ) (i : ι) :
    ((d i : ℝ) + 1) * World.monomialValue d s * (t i - s i) ≤
      World.monomialValue (d + Finsupp.single i 1) t := by
  classical
  letI := Fintype.ofFinite ι
  rw [World.monomialValue, World.monomialValue, Finsupp.prod_pow, Finsupp.prod_pow,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => t j ^ (d + Finsupp.single i 1) j)
      (Finset.mem_univ i), Finsupp.add_apply, Finsupp.single_eq_same, ← mul_assoc, mul_right_comm]
  have h := (pow_gap (hs i) (hst i) (d i)).trans
    (sub_le_self _ (pow_nonneg (hs i).le _))
  refine mul_le_mul h ?_ (Finset.prod_nonneg fun j _ => pow_nonneg (hs j).le _)
    (pow_nonneg ((hs i).trans (hst i)).le _)
  apply Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hs j).le _)
  intro j hj
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, add_zero]
  exact pow_le_pow_left₀ (hs j).le (hst j).le _

private theorem v_nat (w : World) (n : ℕ) : w.v (n : ℂ) ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (w.v.add_le _ _).trans (add_le_add ih (map_one w.v).le)

/-- Differentiation costs no reduction of the open polydisc. -/
theorem converges_pderiv (hf : w.Converges r F) (i : ι) :
    w.Converges r (pderiv i F) := by
  refine World.converges_iff_coeffBound.mpr fun s hs hsr => ?_
  choose t hst htr using fun j => exists_between (hsr j)
  obtain ⟨B, hb⟩ := hf.coeffBound (fun j => ((hs j).trans (hst j)).le) htr
  refine ⟨B / (t i - s i), fun d => ?_⟩
  rw [le_div_iff₀ (sub_pos.mpr (hst i)), coeff_pderiv, map_mul]
  have hv : w.v ((d i : ℂ) + 1) ≤ (d i : ℝ) + 1 :=
    (w.v.add_le _ _).trans (add_le_add (v_nat w _) (map_one w.v).le)
  rw [mul_assoc (w.v (coeff _ F)), mul_assoc (w.v (coeff _ F))]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (w.v.nonneg _)) (hb (d + Finsupp.single i 1))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv
    (World.monomialValue_nonneg _ (fun j => (hs j).le))) (sub_nonneg.mpr (hst i).le)).trans
    (weight_bound hs hst d i)

open ComplexGraph
local notation "w∞" => World.inf (RingEquiv.refl ℂ)

/-- This is the derivative of the centered branch in
`ArcSource.LogOn.marked_samples`. The subtracted Lie value drops out. -/
theorem shiftedLog_partial {h : ℕ} {V k : Type} [CommRing k]
    (δ : V → PowerSeries ℂ) (slots : (Fin h ⊕ Fin h) ↪ V)
    (ψ : k →+* ℂ) (log : Fin h → MvPowerSeries (Fin h) k)
    (t : Unit → ℂ) {r : Fin h → ℝ}
    (hc : ∀ l, w∞.Converges r (MvPowerSeries.map ψ (log l)))
    (hx : (fun i => value δ t (slots (.inl i))) ∈ w∞.disc r) (j l : Fin h) :
    pderiv j (shiftedLog δ slots (fun l => MvPowerSeries.map ψ (log l)) t l) =
      w∞.seriesAt (w∞.sum (MvPowerSeries.map ψ (pderiv j (log l))))
        (fun i => value δ t (slots (.inl i))) := by
  rw [shiftedLog, map_sub, pderiv_C, sub_zero,
    pderiv_seriesAt_sum j (hc l) (converges_pderiv (hc l) j) hx, pderiv_map]

end SectionConjecture.LogBound.TorusExpansion
