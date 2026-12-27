import SectionConjecture.LogBound.SeedEstimates.ArchSlice
import SectionConjecture.LogBound.LocalSplitting.Substitution

/-!
# The mixed point is strictly inside the paid disk

At infinity the bound on a substituted coordinate controls the whole
sum of the absolute values. Its constant term vanishes. Passing to the
actual palette strictly decreases every nonzero term. This supplies the
mixed point and the majorant for a frame on the same wire.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink Transport PeriodCalibration
open OAI.NumberTheory.Transcendence Arith PeriodBounds MarkedSystems
open HodgeBounds FourierGates VolumeComparison Puiseux MarkedCharts MovingGates
open Specialize LocalSplitting
open Real (exp)

variable {J : Type} [Fintype J] {σ : qbar →+* ℂ}

private theorem strict_series {e : J → ℕ+} {h W : J → ℝ} {b : ℝ}
    {f : Puiseux J qbar} (hf : Bill e none σ h 0 b f)
    (pos : ∀ i ∈ f.support, 0 ≤ i ∧ i ≠ 0)
    (lt : ∀ j, h j < W j) {z : J → ℂ} (hz : ∀ j, ‖z j‖ = rad e W j) :
    Absolute σ z f ∧ termNorm σ z f < exp b := by
  let c : J → ℂ := fun j => rad e h j
  have hc (j) : ‖c j‖ = rad e h j := by simp [c, (rad_pos e h j).le]
  have iz : Puiseux.Inside e 0 W z := ⟨fun j => (hz j).le, fun j _ => hz j⟩
  have ic : Puiseux.Inside e 0 h c := ⟨fun j => (hc j).le, fun j _ => hc j⟩
  have H := hf.quote
  have az : Absolute σ z f :=
    H.bulk.absolute_arch rfl H.pole iz (fun j => (lt j).le) () ()
  have ac : Absolute σ c f := H.bulk.absolute_arch rfl H.pole ic le_rfl () ()
  refine ⟨az, ?_⟩
  have bound : termNorm σ c f ≤ exp b := by
    refine ac.summable.tsum_le_of_sum_le (fun s => ?_)
    have hb := H.bulk.term_sum_arch rfl H.pole ic le_rfl s
    rw [depth_zero_right, add_zero] at hb
    exact le_trans (Finset.sum_le_sum fun i _ =>
      by
        have ha := entry_le_opNorm none (termM none σ c (box f) i) () ()
        rw [termM_apply] at ha
        exact ha) hb
  have strict (i) (hi : i ∈ f.support) : ‖term σ z f i‖ < ‖term σ c f i‖ := by
    obtain ⟨nonneg, ne⟩ := pos i hi
    obtain ⟨_, j, hj⟩ := Pi.lt_def.mp (lt_of_le_of_ne nonneg (Ne.symm ne))
    have hd : depth e h i < depth e W i := by
      apply Finset.sum_lt_sum
      · intro x _
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (lt x).le
          (by positivity)) (by exact_mod_cast (show 0 ≤ i x from nonneg x))
      · refine ⟨j, Finset.mem_univ _, ?_⟩
        exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (lt j) (by positivity))
          (by exact_mod_cast (show 0 < i j from hj))
    rw [term, term, norm_mul, norm_mul, norm_mon e hz, norm_mon e hc]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hd))
      (norm_pos_iff.mpr ((map_ne_zero σ).mpr ((HahnSeries.mem_support _ _).mp hi)))
  by_cases empty : f.support = ∅
  · have eq : f = 0 := HahnSeries.support_eq_empty_iff.mp empty
    simp [eq, termNorm, term, Real.exp_pos]
  obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr empty
  refine lt_of_lt_of_le (az.summable.tsum_lt_tsum (fun j => ?_) (strict i hi) ac.summable) bound
  by_cases h : j ∈ f.support
  · exact (strict _ h).le
  · have : f.coeff j = 0 := not_ne_iff.mp (mt (HahnSeries.mem_support f j).mpr h)
    simp [term, this]

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} (w : Wire L ℓ σ)

private theorem strict_data (room : w.Room) (u : Spin) :
    (∀ j ∈ w.s.moved, Absolute σ (w.palette u) (w.s.U j)) ∧
    (∀ j, majPt w.s σ (w.palette u) j <
      rad (rootOrders w.M w.U) (w.w.h (Emb.ofCompleted none σ)) j) ∧
    ∀ j, ‖subPt w.s σ (w.palette u) j‖ ≤ majPt w.s σ (w.palette u) j := by
  let o := Emb.ofCompleted none σ
  have mark (j) (hj : j ∈ w.s.moved) :
      Absolute σ (w.palette u) (w.s.U j) ∧ termNorm σ (w.palette u) (w.s.U j) <
        exp (-(w.w.h o j)) := by
    have H := w.fits.pays o j hj
    rw [show o = Emb.ofCompleted none σ from rfl, Emb.cHom_ofCompleted] at H
    exact strict_series (z := w.palette u) H (fun i hi => ⟨(w.s.U_supp j hj i hi).1,
      (w.s.U_supp j hj i hi).2.1⟩) room (fun i => norm_tint ..)
  refine ⟨fun j hj => (mark j hj).1, fun j => ?_, fun j => ?_⟩
  · by_cases hj : j ∈ w.s.moved
    · rw [majPt, ite_eq_left hj, rad, w.fits.root_moved j hj]
      simpa [termNorm, o] using (mark j hj).2
    · rw [majPt, ite_eq_right hj, Wire.palette, norm_tint, rad, rad, w.fits.root_kept j hj,
        ← w.fits.slope_kept o j hj, Real.exp_lt_exp, neg_lt_neg_iff]
      exact div_lt_div_of_pos_right (room (w.s.ι j)) (by positivity)
  · rw [subPt, majPt]
    split
    · rename_i hj
      exact norm_tsum_le_tsum_norm (mark j hj).1.summable
    · exact le_rfl

/-- The two facts needed for the issued endpoint, at the original
prices. No assumption on the size of the frame group is used. -/
theorem Wire.strict_point (room : w.Room) (u : Spin) :
    (∀ j, ‖subPt w.s σ (w.palette u) j‖ <
      rad (rootOrders w.M w.U) (w.w.h (Emb.ofCompleted none σ)) j) ∧
    ∀ (i : Fin (w.r.n + 1)) f, RunConv w.s σ (w.palette u) ((w.γ i).1 f) := by
  obtain ⟨ha, hb, hc⟩ := strict_data w room u
  refine ⟨fun j => (hc j).trans_lt (hb j), fun i f => ?_⟩
  let e := rootOrders w.M w.U
  let o := Emb.ofCompleted none σ
  let r := Function.update (w.w.h o) none (w.W (w.s.ι none))
  let x := majPt w.s σ (w.palette u)
  have nx (j) : 0 ≤ x j := (norm_nonneg _).trans (hc j)
  have hx : x none = rad e r none := by
    simp only [x, majPt, ite_eq_right w.fits.kept, Wire.palette, norm_tint, rad, e, r,
      Function.update_self, w.fits.root_kept _ w.fits.kept]
  have le : w.w.h o ≤ r := by
    intro j
    by_cases h : j = none
    · subst j
      rw [show r none = w.W (w.s.ι none) from Function.update_self ..,
        ← w.fits.slope_kept o none w.fits.kept]
      exact (room _).le
    · exact le_of_eq (Function.update_of_ne h _ _).symm
  let z : w.U.Var → ℂ := fun j => x j
  have hz (j) : ‖z j‖ = x j := by simp [z, (nx j)]
  obtain ⟨t, ht, hy⟩ := (w.lit i).2
  obtain ⟨p, b, hp⟩ := hy f
  have H := (hp (Emb.ofCompleted none σ) 0).quote
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ht.center, Emb.cHom_ofCompleted] at H
  have hi : Puiseux.Inside e (pin e none (0 + p)) r z := by
    constructor
    · intro j
      rw [hz]
      by_cases h : j = none
      · exact h.symm ▸ hx.le
      · simpa [rad, r, h, e, o, x] using (hb j).le
    · intro j hj
      by_cases h : j = none
      · subst j
        exact (hz none).trans hx
      · simp [pin, h] at hj
  have a : Absolute σ z ((w.γ i).1 f) := by
    exact H.bulk.absolute_arch rfl H.pole hi le () ()
  refine ⟨ha, fun _ _ j _ h => ?_, ?_⟩
  · have hp : 0 < ‖w.palette u (w.s.ι j)‖ := by
      rw [Wire.palette, norm_tint]
      exact rad_pos ..
    exact False.elim ((norm_pos_iff.mp hp) h)
  · have hh := a.summable
    simp only [term, norm_mul, norm_mon_eq_mon_norm, hz] at hh
    exact hh

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
