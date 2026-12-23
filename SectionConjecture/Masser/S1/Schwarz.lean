import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Order

/-!
# Schwarz lemma with multiplicities

Let `F` be an entire function which vanishes at points `q i` (with repetitions allowed,
counted by multiplicity) in the disc of radius `r`. If `|F| ≤ M` on the circle of radius
`R > r`, then `|F| ≤ M (2r / (R - r))^n` on the disc of radius `r`, where `n` is the number
of zeros. This is the extrapolation step of transcendence proofs.
-/

open Metric Finset

namespace SectionConjecture.Masser

/-- The number of indices in `s` at which `q` takes the value `b`. -/
noncomputable abbrev count {ι : Type*} (s : Finset ι) (q : ι → ℂ) (b : ℂ) : ℕ :=
  #{i ∈ s | q i = b}

/-- An entire function whose order at each point is at least the number of times the point is
listed is divisible by the corresponding product of linear factors. -/
theorem exists_eq_prod_mul {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℂ) :
    ∀ {F : ℂ → ℂ}, Differentiable ℂ F →
      (∀ b, (count s q b : ℕ∞) ≤ analyticOrderAt F b) →
      ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = (∏ i ∈ s, (z - q i)) * G z := by
  induction s using Finset.induction_on with
  | empty =>
    intro F hF _
    exact ⟨F, hF, fun z => by simp⟩
  | @insert i s hi ih =>
    intro F hF hord
    have hcount (b : ℂ) : count (insert i s) q b = (if q i = b then 1 else 0) + count s q b := by
      simp only [count, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (fun hm => hi (mem_filter.mp hm).1)]
        ring
      · simp
    have hFa : F (q i) = 0 := by
      have h1 := hord (q i)
      simp only [hcount, ↓reduceIte] at h1
      have h2 : analyticOrderAt F (q i) ≠ 0 := by
        intro h0
        rw [h0] at h1
        simp at h1
      exact ((hF.analyticAt _).analyticOrderAt_ne_zero).mp h2
    let H := dslope F (q i)
    have hH : Differentiable ℂ H := fun z =>
      ((Complex.differentiableOn_dslope (Filter.univ_mem)).mpr hF.differentiableOn).differentiableAt
        Filter.univ_mem
    have hFH : F = (fun z => z - q i) * H := by
      funext z
      have := sub_smul_dslope F (q i) z
      simp only [smul_eq_mul, hFa, sub_zero] at this
      simp [H, this]
    obtain ⟨G, hG, hFG⟩ := ih hH fun b => by
      have h1 := hord b
      rw [hcount, hFH, analyticOrderAt_mul (by fun_prop) (hH.analyticAt b)] at h1
      by_cases hb : b = q i
      · subst hb
        simp only [↓reduceIte, analyticOrderAt_id_sub_const_self] at h1
        push_cast at h1
        exact (ENat.add_le_add_iff_left ENat.one_ne_top).mp h1
      · simp only [show ¬q i = b from Ne.symm hb, ite_false,
          analyticOrderAt_id_sub_const_of_ne hb] at h1
        simpa using h1
    refine ⟨G, hG, fun z => ?_⟩
    rw [hFH, prod_insert hi, Pi.mul_apply, hFG, mul_assoc]

/-- **Schwarz lemma with multiplicities.** -/
theorem norm_le_of_zeros {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℂ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hord : ∀ b, (count s q b : ℕ∞) ≤ analyticOrderAt F b)
    {r R M : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hq : ∀ i ∈ s, ‖q i‖ ≤ r)
    (hM : ∀ w, ‖w‖ = R → ‖F w‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖F z‖ ≤ M * (2 * r / (R - r)) ^ #s := by
  obtain ⟨G, hG, hFG⟩ := exists_eq_prod_mul s q hF hord
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hR : 0 < R := hr.trans_lt hrR
  -- Bound for `G` on the circle of radius `R`.
  have hGR : ∀ w ∈ frontier (closedBall (0 : ℂ) R), ‖G w‖ ≤ M / (R - r) ^ #s := by
    intro w hw
    rw [frontier_closedBall _ hR.ne', mem_sphere_zero_iff_norm] at hw
    have hlow : (R - r) ^ #s ≤ ‖∏ i ∈ s, (w - q i)‖ := by
      rw [norm_prod, ← prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => hRr.le) fun i hi => ?_
      have := norm_sub_norm_le w (q i)
      linarith [hq i hi]
    have hpos : 0 < (R - r) ^ #s := pow_pos hRr _
    rw [le_div_iff₀ hpos]
    calc ‖G w‖ * (R - r) ^ #s ≤ ‖G w‖ * ‖∏ i ∈ s, (w - q i)‖ :=
          mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
      _ = ‖F w‖ := by rw [hFG, norm_mul, mul_comm]
      _ ≤ M := hM w hw
  have hGz : ‖G z‖ ≤ M / (R - r) ^ #s :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
      hG.diffContOnCl hGR (subset_closure (mem_closedBall_zero_iff.mpr (hz.trans hrR.le)))
  have hup : ‖∏ i ∈ s, (z - q i)‖ ≤ (2 * r) ^ #s := by
    rw [norm_prod, ← prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
    have := norm_sub_le z (q i)
    linarith [hq i hi]
  rw [hFG, norm_mul, div_pow, mul_div_assoc', mul_comm M, mul_div_assoc]
  exact mul_le_mul hup hGz (norm_nonneg _) (by positivity)

/-- **Schwarz lemma** for an entire function vanishing to order `T` at `N` distinct points of
the disc of radius `r`: on that disc `|F| ≤ M (2r / (R - r))^(N T)`, where `M` bounds `|F|` on
the circle of radius `R`. -/
theorem norm_le_of_iteratedDeriv_eq_zero {N T : ℕ} (p : Fin N → ℂ) (hp : Function.Injective p)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hvan : ∀ j, ∀ k < T, iteratedDeriv k F (p j) = 0)
    {r R M : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hpr : ∀ j, ‖p j‖ ≤ r)
    (hM : ∀ w, ‖w‖ = R → ‖F w‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖F z‖ ≤ M * (2 * r / (R - r)) ^ (N * T) := by
  classical
  have h := norm_le_of_zeros (univ : Finset (Fin N × Fin T)) (fun i => p i.1) hF ?_ hr hrR
    (fun i _ => hpr i.1) hM hz
  · simpa [card_univ, Fintype.card_prod, Fintype.card_fin] using h
  intro b
  by_cases hb : ∃ j, p j = b
  · obtain ⟨j, rfl⟩ := hb
    have hc : count univ (fun i : Fin N × Fin T => p i.1) (p j) ≤ T := by
      calc count univ (fun i : Fin N × Fin T => p i.1) (p j)
          ≤ #(({j} : Finset (Fin N)) ×ˢ (univ : Finset (Fin T))) := by
            refine card_le_card fun i hi => ?_
            simp only [mem_filter, mem_univ, true_and] at hi
            simp only [mem_product, mem_singleton, mem_univ, and_true]
            exact hp hi
        _ = T := by simp
    refine (Nat.cast_le.mpr hc).trans ?_
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hF.analyticAt _)).mpr (hvan j)
  · push Not at hb
    have : count univ (fun i : Fin N × Fin T => p i.1) b = 0 := by
      simp only [count, card_eq_zero, filter_eq_empty_iff]
      exact fun i _ => hb i.1
    simp [this]

end SectionConjecture.Masser
