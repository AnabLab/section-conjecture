import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The time marking and the deep corrections of the H receiver

Inputs (3) and (4) of `PricePlan.PacketBlocks.specialization`, Proof-InternalSpecialization
§§7–8 and trperiod 854, 982–1013. The time power is prescribed: `θ` is the selected image of
the fixed element `Ground.Rule.t`, and the actual time root raised to the prescribed order is
`θ`. The time depth is `S_time = c★ k^α`, with a constant `0 < c★ < -log ‖θ‖`. Each error is
the actual designated marked entry minus its truncation at `θ`.

The statements here take these data as parameters; identifying them geometrically is left to
the caller.

* `exists_timeCharge`: a constant `c★` with `0 < c★ < -log ‖θ‖ ≤ c★ + rate`.
* `time_marking`: with `S_time = c★ K` the two bounds of input (3) at the scale `K = k^α`.
* `deep_correction`: the bound of input (4). It combines the bound `exp (-A / 2)` on the patch
  (`Selected.near`, with the accuracy `A`) and the tail `τ` of the truncation at `θ`, by the
  ultrametric inequality.
* `eventually_accuracy`: for `ε < γ / 8`, the accuracy `k ^ (1 + γ / 8)` eventually pays
  `2 k ^ (1 + ε)`.
* `eventually_deep_correction`: input (4) along the stages, from the patch accuracy and the
  eventual truncation bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCatalogue

open Filter Real

variable {p : ℕ} [Fact p.Prime]

/-- **The time charge** (trperiod 854; Proof-InternalSpecialization §§7–8). For the
prescribed time power `θ`, with `0 < ‖θ‖ < 1`, and any positive rate there is a constant
`c★` with `0 < c★ < -log ‖θ‖ ≤ c★ + rate`. -/
theorem exists_timeCharge {θ : ℂ_[p]} (h0 : θ ≠ 0) (h1 : ‖θ‖ < 1) {rate : ℝ}
    (hr : 0 < rate) :
    ∃ c : ℝ, 0 < c ∧ c < -Real.log ‖θ‖ ∧ -Real.log ‖θ‖ ≤ c + rate := by
  have hL : 0 < -Real.log ‖θ‖ := neg_pos.2 (Real.log_neg (norm_pos_iff.2 h0) h1)
  have hm : 0 < min rate (-Real.log ‖θ‖) := lt_min hr hL
  refine ⟨-Real.log ‖θ‖ - min rate (-Real.log ‖θ‖) / 2, ?_, ?_, ?_⟩
  · linarith [min_le_right rate (-Real.log ‖θ‖)]
  · linarith
  · linarith [min_le_left rate (-Real.log ‖θ‖)]

/-- **The time marking** (input (3) of `PricePlan.PacketBlocks.specialization`;
Proof-InternalSpecialization §8). If the time depth is `S = c★ K` at the scale `K = k^α > 0`
and `c★ ≤ -log ‖θ‖ ≤ c★ + rate`, then `S / K ≤ -log ‖θ‖ ≤ S / K + rate`. -/
theorem time_marking {θ : ℂ_[p]} {S K c rate : ℝ} (hK : 0 < K) (hS : S = c * K)
    (hlo : c ≤ -Real.log ‖θ‖) (hhi : -Real.log ‖θ‖ ≤ c + rate) :
    S / K ≤ -Real.log ‖θ‖ ∧ -Real.log ‖θ‖ ≤ S / K + rate := by
  rw [hS, mul_div_cancel_right₀ _ hK.ne']
  exact ⟨hlo, hhi⟩

/-- **The deep corrections** (input (4) of `PricePlan.PacketBlocks.specialization`;
Proof-InternalSpecialization §8, trperiod 999–1009). Suppose the actual entry `a` is within
`exp (-A / 2)` of the local coordinate `b` on the patch (`Selected.near`, `A` the accuracy),
and `b` is within `τ` of the truncation `c` at `θ` (the arc tail). If `k ^ (1 + ε) ≤ A / 2`
and `τ ≤ exp (-k ^ (1 + ε))`, then `a` is within `exp (-k ^ (1 + ε))` of `c`. -/
theorem deep_correction {a b c : ℂ_[p]} {A τ k ε : ℝ} (hab : ‖a - b‖ ≤ Real.exp (-(A / 2)))
    (hbc : ‖b - c‖ ≤ τ) (hA : k ^ (1 + ε) ≤ A / 2) (hτ : τ ≤ Real.exp (-(k ^ (1 + ε)))) :
    ‖a - c‖ ≤ Real.exp (-(k ^ (1 + ε))) := by
  have hab' : ‖a - b‖ ≤ Real.exp (-(k ^ (1 + ε))) :=
    hab.trans (Real.exp_le_exp.2 (neg_le_neg hA))
  have h := dist_triangle_max a b c
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
  exact h.trans (max_le hab' (hbc.trans hτ))

/-- **The accuracy pays the deep corrections** (`Stages.accuracy`, `k ^ (1 + γ / 8)`). For
`ε < γ / 8`, eventually in `k` the bound `k ^ (1 + ε) ≤ k ^ (1 + γ / 8) / 2` holds, so
`exp (-accuracy / 2) ≤ exp (-k ^ (1 + ε))`. -/
theorem eventually_accuracy {γ ε : ℝ} (hε : ε < γ / 8) :
    ∀ᶠ k : ℝ in atTop, k ^ (1 + ε) ≤ k ^ (1 + γ / 8) / 2 := by
  have h2 : ∀ᶠ k : ℝ in atTop, 2 ≤ k ^ (γ / 8 - ε) :=
    (tendsto_rpow_atTop (sub_pos.2 hε)).eventually_ge_atTop 2
  filter_upwards [h2, eventually_gt_atTop 0] with k hk hk0
  have e : k ^ (1 + γ / 8) = k ^ (1 + ε) * k ^ (γ / 8 - ε) := by
    rw [← Real.rpow_add hk0]
    ring_nf
  rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hk0.le _)

/-- **The deep corrections along the stages** (input (4) of
`PricePlan.PacketBlocks.specialization`; Proof-InternalSpecialization §8, trperiod 999–1009).
Let `k i → ∞` and `ε < γ / 8`. Suppose eventually:
* the marked entries `a i` are within `exp (-A / 2)` of the values `b i` at the genuine division
  point, at the accuracy `A = k i ^ (1 + γ / 8)` (`Mark.Lifted.near`, `Stages.accuracy`);
* the truncations `c i` at `θ` are within `exp (-k i ^ (1 + ε))` of `b i` (`Rule.deep_tail`, as
  in `ArcInput.tape`).

Then eventually every `a i` is within `exp (-k i ^ (1 + ε))` of `c i`. -/
theorem eventually_deep_correction {ι : Type} {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    {γ ε : ℝ} (hε : ε < γ / 8) {a b c : ℕ → ι → ℂ_[p]}
    (hab : ∀ᶠ i in atTop, ∀ l, ‖a i l - b i l‖ ≤ Real.exp (-k i ^ (1 + γ / 8) / 2))
    (hbc : ∀ᶠ i in atTop, ∀ l, ‖b i l - c i l‖ ≤ Real.exp (-(k i ^ (1 + ε)))) :
    ∀ᶠ i in atTop, ∀ l, ‖a i l - c i l‖ ≤ Real.exp (-(k i ^ (1 + ε))) := by
  filter_upwards [hab, hbc, hk.eventually (eventually_accuracy hε)] with i h₁ h₂ h₃ l
  exact deep_correction (by simpa only [neg_div] using h₁ l) (h₂ l) h₃ le_rfl

end SectionConjecture.LogBound.MarkedCatalogue
