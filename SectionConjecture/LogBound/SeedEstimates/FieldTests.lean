import SectionConjecture.LogBound.SeedEstimates.BranchDepths

/-!
# The coefficient tests on the original thermal filter

Trchoice 6–28 and Proof-SeedSquare §4. For a stationary family of
pools the same mode that pays the comparisons passes all the field
tests for every embedding and exponent. The offsets, number field
and selected embeddings may still depend on the scale and marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Transport Adapter GridEstimates
open Flags RetainedTests ScheduleFields Frame Frame.Budget Amplitude
open JointInputs ChosenModes CalibratedSides Construction
open scoped Grid

local instance fieldSpace : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance fieldArena : Arena.Facts := Arena.Facts.holds

variable {V : Survey} {r : V.Schedule} {N d : ℕ}
    (P : RegionData r N d) (π : ℕ → Demand)
    {Z : Type} [Finite Z] (c : Z → WireCost) (j : Z → ℕ)
    (p : Z → Pool) (l : Z → ℕ) (w : Z → Regime)

/-- Apply the balance and field tests simultaneously to all
stationary pools. No selection of a subsequence is needed. -/
theorem WireCost.outerFields {μ : ℝ} (hμ : 0 < μ)
    (hc : ∀ z, (c z).demand = π (j z))
    (hm : ∀ z, branchBound (w z).C (p z).tax (l z) ≤ (c z).M)
    (A : P.fields.E.calibration.Amplitudes)
    (hu : ∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := r) (impose P π).fields.ok i (A.m i)) :
    ∃ δ : Z → ℝ, (∀ z, 0 < δ z) ∧ ∀ᶠ i in P.fields.L.toFilter, ∀ z,
      (c z).Paid (P.q.Z.fuel i) (dyadic (A.m i)) (δ z) ∧
      ∀ β ∈ Set.Icc μ (w z).βmax, ∀ {o : Extras} {K : Type} [Field K] {φ : K →+* qbar}
        (b : BranchData (p z) o φ) (σ : qbar →+* ℂ),
        (p z).TestedData o (l z) (P.q.Z.fuel i).k (dyadic (A.m i)) σ φ
          (b.branch (pitch (P.q.Z.fuel i).k (w z).C β)) (c z).M := by
  obtain ⟨δ, hd, h⟩ := WireCost.outer P π c j hc A hu
  have hg : Tendsto (fun i => (P.q.Z.fuel i).k) P.fields.L.toFilter atTop := P.q.Z.grows
  refine ⟨δ, hd, ?_⟩
  filter_upwards [h, hg.eventually_ge_atTop 2,
    hg.eventually (eventually_all.mpr fun z => stationary_depths (p z) (w z) hμ)]
    with i hi hk hs z
  refine ⟨hi z, ?_⟩
  intro β hβ o K _ φ b σ
  obtain ⟨order, air⟩ := hs z β hβ
  exact b.tested (hi z) hk (hm z) order (air σ)

end
end SectionConjecture.LogBound.SeedEstimates
