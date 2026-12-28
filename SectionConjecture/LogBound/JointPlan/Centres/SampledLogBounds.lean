import SectionConjecture.LogBound.JointPlan.Centres.ArcOutputLogs
import SectionConjecture.LogBound.JointPlan.Centres.SampledFactorial

/-!
# Uniform bounds for the actual logarithmic slots

The power of the time root and the full analytic tuple supply the only
varying entries in addition to the ramp. Both fixed integer slots are
those of the code at the same scale. The cutoff is independent of the
point count, the marked return and the equation padding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open Filter Scales Coding
open PadicSchanuel Encoding EncodingParameters PriceBounds MovingGates.Radial

theorem powered_time_bound {x : ℂ} {t w : ℝ} (norm : ‖x‖ = Real.exp (-t))
    (lo : 0 ≤ t) (hi : t ≤ w) :
    ‖x‖ ≤ Real.exp w ∧ ‖x⁻¹‖ ≤ Real.exp w := by
  rw [norm_inv, norm, ← Real.exp_neg, neg_neg]
  exact ⟨Real.exp_le_exp.mpr ((neg_le_self lo).trans hi), Real.exp_le_exp.mpr hi⟩

variable (B : Band) (q : Nat.Primes) (m : ℕ)

set_option maxHeartbeats 400000 in
/-- Apply to either side, using `powered_time_bound` for the sampled
time. The logarithmic bound is in the exact coordinates of `torusAt`. -/
theorem eventually_sampled_logs {G H : Hall} (r : Pass G H) {h : ℕ}
    (z : Fin h → C(H.Mark, ℂ)) {U : Set G.Mark} (comp : IsCompact U)
    {R : ℕ} (hR : 0 < R) {F : Type} [Field F] [NumberField F] (β : F) (hβ : β ≠ 0) :
    ∀ᶠ k : ℕ in atTop, ∀ e s, B.admits e s → ∀ v ∈ U,
      ∀ {S : MarkedWires.Shape} {d : ℕ} {J : Ranks.Hodge h d R}
        (T W : FI) (a : HodgeData S J) (ι : a.jets.equationGenerators.α ↪ T.α),
      let A := onColumns T W a ι
      let K := Real.exp ((k : ℝ) ^ s)
      ∀ {arc : Bool} (p : Location A arc) (hx : ∀ i, p.point i ≠ 0)
        (τ : F →ₐ[ℚ] ℂ) (u : ℂˣ), ‖u.val‖ = Real.exp (-((k : ℝ) ^ s)) →
        (‖p.theta‖ ≤ K ∧ ‖p.theta⁻¹‖ ≤ K) →
        (∀ i, ‖p.point i‖ ≤ K ∧ ‖(p.point i)⁻¹‖ ≤ K) →
        let y := sampledValues B q m k p hx (Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)) u
        let L := A.chosenOutputLog y (fun j => z j (r.lift v))
        (∀ i, unitBound K (y i)) ∧ ‖(y (.inr 2)).val‖ ≤ 1 ∧
        ∀ i, ‖L i‖ ≤ (k : ℝ) ^ 2 := by
  obtain ⟨M, bound⟩ := Finite.exists_le (fun τ : F →ₐ[ℚ] ℂ => max ‖τ β‖ ‖(τ β)⁻¹‖)
  have hn : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have grow := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop (max 2 M)
  filter_upwards [eventually_ge_atTop 2, hn.eventually (eventually_ge_atTop (1 + Real.pi)),
    hn.eventually grow, hn.eventually (eventually_code_slots B q m R hR),
    eventually_marked_logs r z comp] with k hk hC large code logs
  intro e s hadm v hv S d J T W a ι A K arc p hx τ u hu ht hp y L
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : 1 / 2 ≤ s := by linarith [(B.admitted_common hadm).floor]
  have le : max 2 M ≤ K := large.trans ((Real.rpow_le_rpow_of_exponent_le hk' hs).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  have hu' : unitBound K u := by
    rw [unitBound, Units.val_inv_eq_inv_val]
    exact powered_time_bound hu (Real.rpow_nonneg (Nat.cast_nonneg _) _) le_rfl
  let b := Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)
  have hb : unitBound K b := by
    rw [unitBound, Units.val_inv_eq_inv_val]
    exact max_le_iff.mp ((bound τ).trans ((le_max_right _ _).trans le))
  obtain ⟨hD, hJ⟩ := code e s hadm
  have all : ∀ i, unitBound K (y i) := sampledValues_bound B q m k p hx b u
    ((le_max_left _ _).trans le) hD hJ hb hu' ht hp
  refine ⟨all, ?_, A.chosenOutputLog_square (C := 1) y _ hk hadm hC (logs v hv)
    all (by unfold K; rw [one_mul])⟩
  change ‖u.val‖ ≤ 1
  rw [hu]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
