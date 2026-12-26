import SectionConjecture.LogBound.SeedEstimates.CommonField
import SectionConjecture.LogBound.SeedEstimates.WireRates

/-!
# Two depths on the selected thermal input

Trchoice 6–28, 89–104. The sampling depth is a power of k.
The cusp has depth C k. Test these depths against the same mesh
used for gate evaluation. For a stationary pool the threshold is
uniform over all its coefficient embeddings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates
open OAI.AlgebraicGeometry.ZilberPink Transport Adapter GridEstimates
open Transport.Port (arch)
open scoped Grid
open Filter Construction

variable {p : Pool} {o : Extras} {K : Type} [Field K] {φ : K →+* qbar}
    {k η δ β μ : ℝ} {w : Regime} {d : ℕ}

/-- The cutback depends on the depth and the per-mode multiplier.
This bound can be fixed for all pools using those two numbers. -/
def branchBound (C : ℝ) (tax d : ℕ) : ℕ := max (2 * (2 ^ d * tax)) (⌈C⌉₊ + 1)

/-- The height threshold for the order of the two depths
is independent of the exponent in the prescribed range. -/
theorem orderedDepths (w : Regime) :
    ∀ᶠ k : ℝ in atTop, ∀ β ≤ w.βmax, k ^ β ≤ w.C * k := by
  have ht := tendsto_rpow_neg_atTop (sub_pos.mpr w.upper)
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually_le_const w.depth]
    with k hk h β hβ
  have hp := zero_lt_one.trans_le hk
  rw [neg_sub, Real.rpow_sub hp, Real.rpow_one, div_le_iff₀ hp] at h
  exact (Real.rpow_le_rpow_of_exponent_le hk hβ).trans h

/-- For varying pools it suffices to compare the single
archimedean slope with a lower sampling depth. -/
theorem aired_of_lower {σ : qbar →+* ℂ} (hk : 1 ≤ k)
    (order : k ^ β ≤ w.C * k) (lo : μ ≤ β) (hs : p.w.s (arch σ) < k ^ μ) :
    p.Aired σ (pitch k w.C β) := by
  have h := hs.trans_le (Real.rpow_le_rpow_of_exponent_le hk lo)
  rintro (_|_)
  · exact h.trans_le order
  · exact h

/-- On a stationary pool, all embeddings pass the field test
for every exponent in the allowed range, simultaneously. -/
theorem stationary_depths (p : Pool) (w : Regime) (hμ : 0 < μ) :
    ∀ᶠ k : ℝ in atTop, ∀ β ∈ Set.Icc μ w.βmax, k ^ β ≤ w.C * k ∧
      ∀ σ, p.Aired σ (pitch k w.C β) := by
  obtain ⟨g, _, _, hg⟩ := p.w.s.envelope
  filter_upwards [eventually_ge_atTop (1 : ℝ), orderedDepths w,
    (tendsto_rpow_atTop hμ).eventually_gt_atTop (g none)] with k hk h hl β hβ
  exact ⟨h β hβ.2, fun σ => aired_of_lower hk (h β hβ.2) hβ.1
    ((hg (arch σ)).trans_lt hl)⟩

variable [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {c : WireCost}

/-- The same paid entry gives the arithmetic field test for the
evaluations and the modulus. No new choices of modes or roots. -/
theorem BranchData.tested (b : BranchData p o φ) {σ : qbar →+* ℂ}
    (paid : c.Paid F η δ) (hk : 2 ≤ F.k) (hM : branchBound w.C p.tax d ≤ c.M)
    (order : F.k ^ β ≤ w.C * F.k) (air : p.Aired σ (pitch F.k w.C β)) :
    p.TestedData o d F.k η σ φ (b.branch (pitch F.k w.C β)) c.M := by
  have h : ⌈w.C⌉₊ + 1 ≤ c.M := (le_max_right ..).trans hM
  have hm : w.C ≤ (c.M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans h))
  exact ⟨⟨hk, paid.pos, paid.unit, order, (Nat.succ_pos _).trans_le h,
    mul_le_mul_of_nonneg_right hm (by linarith)⟩, (le_max_left ..).trans hM, rfl, b.cover, air⟩

end
end SectionConjecture.LogBound.SeedEstimates
