import SectionConjecture.LogBound.JointPlan.Centres.ProbeState
import SectionConjecture.LogBound.Active.Markers
import OAI.AlgebraicGeometry.ZilberPink.Availability.Target
import OAI.AlgebraicGeometry.ZilberPink.Availability.WeightGauge

/-!
# Dyadic markers for an integral weight flag

For #2721 and #3672 doubt 3. Work before the common shift of the
moving block, in one ordered weight-adapted Betti basis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.ProbeState

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open Nonstandard Grid Availability PadCalculus
open Matrix

variable [M : World] [Arith M] [BandRules M] {I : Type} [DecidableEq I] [Fintype I]
  {k : ★ ℝ}

/-- The square-root weight convention gives half the integral weight as marker.
Keep the original flags and replace only the real gauge. -/
theorem markers_of_matches (hk : Huge k) (X : Case I) (wt : I → ℤ)
    (h : Matches (Subpower k) (rootK k) (FlagInterpolation.std (-wt)) X.D) :
    ∃ E : Case I, E.F = X.F ∧ E.G = X.G ∧
      Active.Markers k E (fun j => (wt j : ℝ) / 2) ∧ GaugeClose (Subpower k) X.D E.D := by
  have : Giant k := ⟨hk⟩
  -- The matched gauge is close to the weight gauge at the square root of `k`.
  have close := h.like (matches_std (rootK k) (-wt)) (rootK_ge_one k)
  -- The weight gauge is the gauge of the half weights.
  have half (i : I) : realEmbed ((wt i : ℝ) / 2) = (wt i : ★ ℝ) / 2 := by
    rw [map_div₀, map_intCast, map_ofNat]
  have gauge : weightDiag (-wt) (rootK k) =
      powers hk.pos (fun i => realEmbed ((wt i : ℝ) / 2)) := by
    refine Units.ext ?_
    rw [weightDiag_val]
    change _ = diagonal fun j => k ^ (-realEmbed ((wt j : ℝ) / 2))
    congr 1
    funext i
    rw [Pi.neg_apply, Units.val_zpow_eq_zpow_val, rootK_eq hk.one_le, RealAPI.sqrt_eq_rpow,
      ← RealAPI.rpow_intCast, ← RealAPI.rpow_mul hk.pos.le, half]
    congr 1
    push_cast
    ring
  rw [gauge] at close
  -- Dyadic exponents for the half weights, bounded by one natural number.
  obtain ⟨P, hP⟩ := exists_nat_ge (∑ i, |(wt i : ℝ)|)
  have bound (i : I) : |(wt i : ℝ) / 2| ≤ P := by
    have := Finset.single_le_sum (f := fun j => |(wt j : ℝ)|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
    rw [abs_div, abs_two]
    linarith [abs_nonneg (wt i : ℝ)]
  obtain ⟨n, hn, -⟩ := Active.place (w := fun i => (wt i : ℝ) / 2) hk bound
  let E : Case I := ⟨X.F, X.G, Active.dyadic n⟩
  have marks : Active.Markers k E (fun j => (wt j : ℝ) / 2) := ⟨n, rfl, hn⟩
  refine ⟨E, rfl, rfl, marks, close.trans (powers_close hk marks
    (fun j => Limited.map_real realEmbed _) (fun j => (st_map_real realEmbed _).symm)).symm⟩

end SectionConjecture.LogBound.JointPlan.ProbeState
