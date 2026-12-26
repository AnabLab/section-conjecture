import SectionConjecture.LogBound.LocalSplitting.Substitution

/-!
# Majorants at the receiver

Trmark 119–141. To substitute in a convergent series, bound the real
sum of the norms of all terms of each argument. A small evaluated
argument alone would not control the rearranged double sum.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MovingGates Specialize
open Real (exp)

variable {I J K : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : Subst I J K} {f : Puiseux I K}

section General

variable {W : Type} [NormedField W] {σ : K →+* W} {z : J → W}

omit [Fintype I] [DecidableEq J] in
theorem maj_nonneg (s : Subst I J K) (σ : K →+* W) (z : J → W) (i : I) :
    0 ≤ majPt s σ z i := by
  rw [majPt]
  split
  · exact tsum_nonneg fun _ => norm_nonneg _
  · exact norm_nonneg _

private theorem bound_sum {X Y : Type} [CompleteSpace W] (a : X → Y → W) (b : Y → W)
    (c : X → ℝ) (hc : Summable c) (ha : ∀ i, Summable fun j => ‖a i j‖)
    (hb : Summable fun j => ‖b j‖) (h : ∀ j, HasSum (fun i => a i j) (b j))
    (hle : ∀ i, ∑' j, ‖a i j‖ ≤ c i) :
    ∑' j, ‖b j‖ ≤ ∑' i, c i := by
  have hs := hc.of_nonneg_of_le (fun i => tsum_nonneg fun j => norm_nonneg (a i j)) hle
  have hd : Summable fun p : X × Y => ‖a p.1 p.2‖ :=
    (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨ha, hs⟩
  have hd' : Summable fun p : Y × X => ‖a p.2 p.1‖ := hd.prod_symm
  have hb' (j) : ‖b j‖ ≤ ∑' i, ‖a i j‖ :=
    (h j).norm_le_of_bounded (hd'.prod_factor j).hasSum fun _ => le_rfl
  calc
    _ ≤ ∑' j, ∑' i, ‖a i j‖ := hb.tsum_le_tsum hb' hd'.prod
    _ = ∑' i, ∑' j, ‖a i j‖ := Summable.tsum_comm (f := fun i j => ‖a i j‖) hd
    _ ≤ _ := hs.tsum_le_tsum hle hc

/-- Bound the whole series after substitution by the iterated sum of
absolute values. The summation here is over the original arguments. -/
theorem RunConv.termNorm_le [CompleteSpace W] (hc : RunConv s σ z f) (hf : f ∈ s.Rooted) :
    termNorm σ z (s.run f) ≤ ∑' i, ‖σ (f.coeff i)‖ * mon (majPt s σ z) i := by
  have h := absolute_eval_term s hc.U hf hc.reg
  exact bound_sum (fun i => term σ z (s.term f i)) (term σ z (s.run f))
    (fun i => ‖σ (f.coeff i)‖ * mon (majPt s σ z) i) hc.maj
    (fun i => (h i).1.summable) (hc.value hf).1.summable
    (fun a => hasSum_term_run s f a) (fun i => (h i).2.2)

end General

variable {W : Type} [NormedField W] {σ : K →+* W} {z : J → W}
  {e : I → ℕ+} {h r : I → ℝ} {m : I → ℤ} {b : ℝ}

omit [DecidableEq I] in
/-- Sum over the original mesh. The exact radius is used in each
coordinate where a negative exponent can occur. -/
theorem majorant_sum (hp : ∀ i ∈ f.support, 0 ≤ i + m)
    (hc : ∀ i ∈ f.support, ‖σ (f.coeff i)‖ ≤ exp (b + depth e h (i + m))) {x : I → ℝ} (hx : 0 ≤ x)
    (hi : Inside e m r x) (hg : ∀ j, h j < r j) (t : Finset (I → ℤ)) :
    ∑ i ∈ t, ‖σ (f.coeff i)‖ * mon x i ≤ exp (b + depth e r m + geo e (r - h)) := by
  refine sum_le_geo e (h := r-h) (fun j => sub_pos.mpr (hg j)) m t fun i hip => ?_
  have hs : i ∈ f.support := by
    by_contra hn
    have hz := not_ne_iff.mp (mt (HahnSeries.mem_support _ _).mpr hn)
    simp [hz] at hip
  have hm := hp _ hs
  have hle := norm_mon_le e (i := i) hi.le_rad (fun j hj => hi.eq_rad j (by
    have hh := hm j
    change 0 ≤ i j + m j at hh
    omega))
  refine ⟨hm, ?_⟩
  refine (mul_le_mul (hc _ hs) ((Real.le_norm_self _).trans hle)
    (Finset.prod_nonneg (fun j _ => zpow_nonneg (hx j) _)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, depth_sub_left, depth_add_right e r]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Strict room for the majorant gives both convergence and a bound
for the next substitution. -/
theorem runConv_of_bounds [CompleteSpace W] (hp : ∀ i ∈ f.support, 0 ≤ i + m)
    (hc : ∀ i ∈ f.support, ‖σ (f.coeff i)‖ ≤ exp (b + depth e h (i + m)))
    (hr : f ∈ s.Rooted)
    (hu : ∀ j ∈ s.moved, Absolute σ z (s.U j))
    (hi : Inside e m r (majPt s σ z)) (hg : ∀ j, h j < r j) :
    RunConv s σ z f ∧ termNorm σ z (s.run f) ≤ exp (b + depth e r m + geo e (r-h)) := by
  have hb := majorant_sum hp hc (maj_nonneg s σ z) hi hg
  have hn (i : I → ℤ) : 0 ≤ ‖σ (f.coeff i)‖ * mon (majPt s σ z) i :=
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ => zpow_nonneg (maj_nonneg s σ z j) _)
  have hc : RunConv s σ z f := by
    refine ⟨hu, fun i hif j hj hz => ?_, summable_of_sum_le hn hb⟩
    by_contra! hneg
    have hm := hp _ hif j
    change 0 ≤ i j + m j at hm
    have he := hi.eq_rad j (by omega)
    rw [majPt, ite_eq_right hj, hz, norm_zero, norm_zero] at he
    exact (rad_pos e r j).ne he
  exact ⟨hc, (hc.termNorm_le hr).trans (hc.maj.tsum_le_of_sum_le hb)⟩

theorem runConv_of_bill {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {z : J → completedAt v} (hf : Bill e v σ h m b f) (hr : f ∈ s.Rooted)
    (hu : ∀ j ∈ s.moved, Absolute σ z (s.U j))
    (hi : Inside e m r (majPt s σ z)) (hg : ∀ j, h j < r j) :
    RunConv s σ z f ∧ termNorm σ z (s.run f) ≤ exp (b + depth e r m + geo e (r-h)) :=
  runConv_of_bounds hf.support (fun i _ => hf.norm_le i) hr hu hi hg

end SectionConjecture.LogBound.LocalSplitting
