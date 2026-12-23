import SectionConjecture.LogBound.WireDecay.Bound

/-!
# The uniform exponential bound for a single heated wire

Lemma 22.1 (`lem:compile5`). Place the auxiliary hub at
horizontal offset d/4. If the squared temperature times the
log dimension is at most d²/4, the prefactor is at most 2d.
The two directions have the same estimate.
-/

open Matrix

namespace SectionConjecture.LogBound.WireDecay

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Window (belt rack aisle)
open OAI.Analysis
open Volume (Decay)
open Filter ValuedAction WireTensor ValuedReading
open ValuedScan (cutAt scan)
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {R S : Reg ι} [ValuedLatticeLaws]
  {a b d : ℝ}

omit [HasFullValueGroup] [ValuedLatticeLaws] in
/-- Normalize the offset bound to the exponential used by the
quadratic tail criterion. -/
theorem offset (hd : 0 < d) (s : ℝ) :
    WireBound.majorant (d / 4) (d ^ 2 / 4) s ≤ 2 * d * Real.exp (-s / d) := by
  have he : Real.exp (1 / 2) ≤ 2 := by
    apply (Real.exp_bound_div_one_sub_of_interval
      (x := 1 / 2) (by norm_num) (by norm_num)).trans
    norm_num
  rw [WireBound.majorant, show 4 * (d / 4) = d by ring,
    show (d ^ 2 / 4 / (2 * (d / 4)) - s) / d = 1 / 2 + -s / d by
      field_simp
      ring, Real.exp_add]
  rw [← mul_assoc, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hd.le) (Real.exp_pos _).le

/-- A single heated wire bounded in units d. The scale and the
temperature are fixed on the cloud, but may vary between tests. -/
theorem active (hd : 0 < d)
    (h : ∀ᶠ i in W.U, (a * W.eps i) ^ 2 * Real.log (R.dim i) ≤ d ^ 2 / 4) :
    Rate (Product.active W R a) d := by
  have hh : 0 < d / 4 := by positivity
  have ht := (W.eps_zero.const_mul a).abs
  rw [mul_zero, abs_zero] at ht
  have ha := WireBound.mild W a
  have hz : W.Mild (fun i => |(0 : ℝ)| / W.eps i) := by simpa using W.mild_const 0
  have he : ∀ᶠ i in W.U, |a * W.eps i| ≤ d / 4 ∧
      (a * W.eps i) ^ 2 * Real.log (R.dim i) ≤ d ^ 2 / 4 :=
    (ht.eventually_le_const hh).and h
  refine ⟨hd, WireBound.single ha hh he, ?_, ?_⟩
  · intro q _
    apply le_trans _ (offset hd q)
    rw [← liftH_le (H := RealGerm W.U), Component.liftH_call]
    apply WireBound.calls (R := R) hz ha hh
    filter_upwards [he] with i hi
    simpa only [abs_zero, zero_sub, neg_sq] using And.intro hh.le hi
  · intro q _
    apply le_trans _ (offset hd q)
    rw [← liftH_le (H := RealGerm W.U), Component.liftH_call]
    apply WireBound.calls (R := R) ha hz hh
    filter_upwards [he] with i hi
    simpa only [abs_zero, sub_zero] using And.intro hi.1 (And.intro hh.le hi.2)

open Topology

/-- For a register of known rate the strict numerical inequality
suffices, with no uniformity in the index of eventual validity. -/
theorem of_rate {c : ℝ} (hd : 0 < d)
    (hr : Tendsto (fun i => W.eps i ^ 2 * Real.log (R.dim i)) W.U (𝓝 c))
    (hc : a ^ 2 * c < d ^ 2 / 4) :
    Rate (Product.active W R a) d := by
  apply active hd
  filter_upwards [(hr.const_mul (a ^ 2)).eventually_le_const hc] with i hi
  rwa [mul_pow, mul_assoc]

end
end SectionConjecture.LogBound.WireDecay
