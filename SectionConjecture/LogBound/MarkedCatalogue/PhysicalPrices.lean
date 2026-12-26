import SectionConjecture.LogBound.MarkedCatalogue.FixedGates
import SectionConjecture.LogBound.MarkedCatalogue.ArcFits

/-!
# Physical estimates for both types of gate block

Proof-PrescribedRows §§5–6 and trchoice 165–206. Separate the
moving and Taylor contributions. For a lead block the time variables
use the arc depth, while every other variable includes the ramp slope.
Neither computation needs a separate estimate on the scalar matrices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples.MarkedRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot PriceRows FullRows CostedLists PriceBounds Scales

attribute [local instance] fintype field number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h o : ℕ} {q : ℝ}
  (v : MarkedRows hk b j h q o) {E : Envelope} {m : ℕ}
  {a s g H C₁ C₂ : ℝ} {d : v.L → ℝ}

/-- The part of the gate estimate shared by the ordinary and arc
calculations. The number of variables, the normalization and the
growth bound do not include a factor for the number of markings. -/
structure Estimates (E : Envelope) (H s g C₁ C₂ : ℝ)
    (c : Cutoffs κ (Flags.Amplitude.dyadic m) b j)
    (u w : GrowthBudget v.K v.e) : Prop where
  active : 2 ≤ m
  count : (Fintype.card v.L : ℝ) ≤ v.N
  size : v.N ≤ E.F
  windows : v.Z ≤ E.F * (κ / κ ^ s) ^ 2
  stack : v.R ≤ ⌊E.F⌋₊
  scalar : v.t = rowsScalarBudget v.e v.rows
  merge : v.s = u.merge w
  one : 1 ≤ g
  growth : 5 * g ≤ E.C * (1 + Real.log κ) ^ E.degree
  moving : u.offset ≤ C₁
  remaining : w.offset ≤ C₂ + g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)) +
    g * ((1 + 2 ^ c.taylor) * κ)

namespace Estimates

variable {v} {c : Cutoffs κ (Flags.Amplitude.dyadic m) b j}
  {u w : GrowthBudget v.K v.e} {B : Band}

/-- Price both signs of a common or internal entry from the
ordinary depths at its actual cutoff. -/
theorem common (z : v.Estimates E H s g C₁ C₂ c u w) (hH : 1 ≤ H)
    (hd : ∀ i, 1 ≤ d i) (hs : ∀ i, u.slope i + w.slope i ≤ d i * (g * H))
    (ht : ∀ i, d i * κ ^ s ≤ 5 * g * v.S i) :
    v.CommonBudget E (E.fixedCosts C₁ C₂).offset H (κ⁻¹ + H / κ ^ s) s := by
  apply Parts.budget _ hH
  exact ⟨z.count, z.size, z.windows, z.scalar, rational_of_format z.size, z.stack,
    m, z.active, c, u, w, g, d, z.merge, z.one, z.growth, z.moving, z.remaining, hd, hs, ht⟩

/-- Price the lead entry at its two different depths with the
same scalar, moving and stacking contributions as above. -/
theorem arc (z : v.Estimates E (ordinary B κ) s g C₁ C₂ c u w)
    (time : Set v.L) (hd : ∀ i, 1 ≤ d i)
    (hs : ∀ i ∉ time, u.slope i + w.slope i ≤ d i * (g * (ordinary B κ + ramp B κ)))
    (ht : ∀ i ∉ time, d i * κ ^ s ≤ 5 * g * v.S i)
    (hs' : ∀ i ∈ time, u.slope i + w.slope i ≤ d i * g)
    (ht' : ∀ i ∈ time, d i * κ ^ a ≤ 5 * g * v.S i) :
    v.CommonBudget E (E.fixedCosts C₁ C₂).offset (ordinary B κ) (RowCost.arch B κ a s) s := by
  refine arcBudget_of_gates v B (C := C₁ + C₂) z.one z.count z.size z.windows z.growth
    (by positivity) (one_le_pow₀ (by norm_num)) (dyadic_paired_le z.active)
    c.motion (c.degree hk z.one) ?_ ?_ z.scalar time hd ?_ ht ?_ ht'
  · have hcost := offset_of_format z.size z.scalar
    have hlog : Real.log v.R ≤ Real.log ⌊E.F⌋₊ := by
      by_cases hr : v.R = 0
      · rw [hr, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg _
      exact Real.log_le_log (by positivity) (by exact_mod_cast z.stack)
    unfold Fixed.offset Envelope.fixedCosts
    dsimp
    gcongr
  · rw [z.merge, offset_merge]
    linarith only [z.moving, z.remaining]
  · intro i hi
    rw [z.merge]
    exact (slope_merge_le u w i).trans (hs i hi)
  · intro i hi
    rw [z.merge]
    exact (slope_merge_le u w i).trans (hs' i hi)

end Estimates
end
end SectionConjecture.LogBound.SignedSamples.MarkedRows

namespace SectionConjecture.LogBound.SignedSamples.GateBlock

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation PriceRows FullRows CostedLists MarkedCatalogue PriceBounds

attribute [local instance] fintype field number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h o m : ℕ} {M : ℝ}
  (v : GateBlock hk b j h o M) {E : Envelope}
  {s g H C₁ C₂ A W L : ℝ}

/-- Choose the common stack bound and pay the scalar entries once.
The estimates on the raw gates suffice uniformly on the whole mesh. -/
theorem estimates (hf : v.N ≤ E.F) (hcount : (Fintype.card v.L : ℝ) ≤ v.N)
    (hs : s ≤ 1) (hA : 0 < A) (hw : W ≤ L * (κ / κ ^ s) ^ 2) (hfee : 5 * L ≤ A * E.F)
    (c : Cutoffs κ (Flags.Amplitude.dyadic m) b j) (hm : 2 ≤ m)
    (u w : GrowthBudget v.K v.e) (hu : v.s = u.merge w)
    (hg : 1 ≤ g) (hl : 5 * g ≤ E.C * (1 + Real.log κ) ^ E.degree)
    (h₁ : u.offset ≤ C₁)
    (h₂ : w.offset ≤ C₂ + g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)) +
      g * ((1 + 2 ^ c.taylor) * κ)) {x : ℝ} (hx : |x| ≤ M) :
    ((v.capped hf).marked A W hx).Estimates E H s g C₁ C₂ c u w :=
  ⟨hm, hcount, hf, normalization_le (by linarith only [hk]) hs hA hw hfee,
    le_rfl, rfl, hu, hg, hl, h₁, h₂⟩

/-- Choosing the common stack bound leaves the two signed tests unchanged. -/
theorem capped_test (hf : v.N ≤ E.F) (A W : ℝ) {x : ℝ} (hx : |x| ≤ M)
    (ε : Bool) (i : Fin h) :
    (((v.capped hf).marked A W hx).suite ε).T i = ((v.marked A W hx).suite ε).T i :=
  rfl

end
end SectionConjecture.LogBound.SignedSamples.GateBlock
