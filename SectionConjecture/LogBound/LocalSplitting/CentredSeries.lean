import SectionConjecture.LogBound.LocalSplitting.Majorant

/-!
# Substitution into a centred chart series

Trperiod 982–1013. The original variables of the chart have ordinary
degree. The radius depends on their number and the slope of the chart
coefficients. It is independent of the orders of any roots used to
evaluate the corrected coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MovingGates Specialize
open Real (exp)

variable {I J K W : Type} [Field K] [NormedField W] [CompleteSpace W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {σ : K →+* W} {z : J → W} {s : Subst I J K} {f : Puiseux I K}

/-- A unit of extra slope for convergence, with the cost of the
geometric sum taken in the original, unrooted coordinates. -/
def chartDepth (I : Type) [Fintype I] (C D : ℝ) : ℝ :=
  C + (geo (fun _ : I => 1) (fun _ => 1) + D) + 1

omit [DecidableEq I] in
private theorem one_le_weight {i : I → ℤ} (hi : 0 ≤ i) (hne : i ≠ 0) :
    (1 : ℝ) ≤ ∑ j, (i j : ℝ) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hj' : (1 : ℤ) ≤ i j := by
    have := hi j
    change 0 ≤ i j at this
    change i j ≠ 0 at hj
    omega
  have hpos (l) : 0 ≤ (i l : ℝ) := by exact_mod_cast hi l
  exact (show 1 ≤ (i j : ℝ) by exact_mod_cast hj').trans
    (Finset.single_le_sum (fun l _ => hpos l) (Finset.mem_univ j))

/-- For a prescribed output depth D, bound the sum of norms of the
substituted increment by exp(−D), including at zero correction. -/
theorem runConv_centred {C D : ℝ} (hD : 0 ≤ D)
    (hp : ∀ i ∈ f.support, 0 ≤ i) (hz : f.coeff 0 = 0)
    (hf : ∀ i ∈ f.support, ‖σ (f.coeff i)‖ ≤ exp (C * ∑ j, (i j : ℝ)))
    (hu : ∀ j ∈ s.moved, Absolute σ z (s.U j))
    (hr : ∀ j, majPt s σ z j ≤ exp (-chartDepth I C D)) :
    RunConv s σ z f ∧ termNorm σ z (s.run f) ≤ exp (-D) := by
  let e := fun _ : I => (1 : ℕ+)
  let g := geo e (fun _ => 1)
  let h := fun _ : I => C + (g + D)
  let r := fun _ : I => chartDepth I C D
  have hg : 0 ≤ g := geo_nonneg _ fun _ => one_pos
  have hm : ∀ i ∈ f.support, 0 ≤ i + (0 : I → ℤ) := fun i hi => by
    simpa only [add_zero] using hp i hi
  have hc (i) (hi : i ∈ f.support) :
      ‖σ (f.coeff i)‖ ≤ exp (-(g+D) + depth e h (i + 0)) := by
    have hw := one_le_weight (hp _ hi) (fun e => by subst i; exact hi hz)
    refine (hf i hi).trans (Real.exp_le_exp.mpr ?_)
    simp only [add_zero, depth, e, h, PNat.val_ofNat, Nat.cast_one, div_one, ← Finset.mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left hw (add_nonneg hg hD)]
  have hi : Inside e 0 r (majPt s σ z) := by
    refine ⟨fun j => ?_, fun j hj => False.elim (lt_irrefl _ hj)⟩
    simpa [rad, e, r, Real.norm_of_nonneg (maj_nonneg s σ z j)] using hr j
  have hsub : r - h = fun _ => (1 : ℝ) := by
    funext j
    change C + (g + D) + 1 - (C + (g + D)) = 1
    ring
  have hlt (j) : h j < r j := by
    change C + (g + D) < C + (g + D) + 1
    linarith
  obtain ⟨h₁, h₂⟩ := runConv_of_bounds hm hc (fun i ha j _ => hp i ha j) hu hi hlt
  refine ⟨h₁, h₂.trans (Real.exp_le_exp.mpr ?_)⟩
  rw [hsub, depth_zero_right]
  change -(g + D) + 0 + g ≤ -D
  linarith

section Marking

variable {V : Type} [Fintype V] [DecidableEq V] {v : Option Nat.Primes}
  {σ : K →+* completedAt v} {z : J → completedAt v}
  {e : V → ℕ+} {h r : V → ℝ} {m : V → ℤ} {b : ℝ}

/-- First substitute into the ordinary chart increments, then into the
full marking. At kept variables with a pole retain the exact radius. -/
theorem runConv_chart (u : Subst I J K) (s : Subst V J K) (f : V → Puiseux I K)
    {C D : ℝ} (hD : 0 ≤ D)
    (hp : ∀ j ∈ s.moved, ∀ i ∈ (f j).support, 0 ≤ i)
    (hz : ∀ j ∈ s.moved, (f j).coeff 0 = 0)
    (hf : ∀ j ∈ s.moved, ∀ i ∈ (f j).support, ‖σ ((f j).coeff i)‖ ≤ exp (C * ∑ k, (i k : ℝ)))
    (hu : ∀ j ∈ u.moved, Absolute σ z (u.U j))
    (hr : ∀ j, majPt u σ z j ≤ exp (-chartDepth I C D))
    (hs : ∀ j ∈ s.moved, s.U j = u.run (f j))
    (hm : ∀ j ∈ s.moved, m j ≤ 0 ∧ exp (-D) ≤ rad e r j)
    (hk : ∀ j ∉ s.moved, ‖z (s.ι j)‖ ≤ rad e r j ∧ (0 < m j → ‖z (s.ι j)‖ = rad e r j))
    {g : Puiseux V K} (hb : Bill e v σ h m b g) (hg : g ∈ s.Rooted)
    (hlt : ∀ j, h j < r j) :
    RunConv s σ z g ∧ termNorm σ z (s.run g) ≤ exp (b + depth e r m + geo e (r-h)) := by
  have harg (j) (hj : j ∈ s.moved) : Absolute σ z (s.U j) ∧ termNorm σ z (s.U j) ≤ exp (-D) := by
    rw [hs j hj]
    obtain ⟨hc, he⟩ := runConv_centred hD (hp j hj) (hz j hj) (hf j hj) hu hr
    exact ⟨(hc.value (fun i hi k _ => hp j hj i hi k)).1, he⟩
  refine runConv_of_bill hb hg (fun j hj => (harg j hj).1) ⟨fun j => ?_, fun j hj => ?_⟩ hlt
  · rw [Real.norm_of_nonneg (maj_nonneg s σ z j), majPt]
    split
    · rename_i hj
      exact (harg j hj).2.trans (hm j hj).2
    · rename_i hj
      exact (hk j hj).1
  · have hkeep : j ∉ s.moved := fun h => hj.not_ge (hm j h).1
    rw [Real.norm_of_nonneg (maj_nonneg s σ z j), majPt, ite_eq_right hkeep]
    exact (hk j hkeep).2 hj

end Marking

end SectionConjecture.LogBound.LocalSplitting
