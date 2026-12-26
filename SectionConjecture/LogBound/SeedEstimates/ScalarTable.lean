import SectionConjecture.LogBound.SeedEstimates.FieldTests

/-! Trchoice 6–28 and 89–104. Issue the scalar table after fixing the
thermal index. Its number of marks, offsets and pools need no fixed
finite list. Only the payment schedule and slope allowance are fixed. -/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Transport Adapter GridEstimates
open Transport.Port (arch)
open Flags RetainedTests ScheduleFields Frame Frame.Budget Amplitude
open JointInputs ChosenModes CalibratedSides Construction
open scoped Grid

local instance tableSpace : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance tableArena : Arena.Facts := Arena.Facts.holds

variable {V : Survey} {r : V.Schedule} {N d : ℕ}
    (P : RegionData r N d) (π : ℕ → Demand)
    {Z : Type} (c : Z → WireCost) (j : Z → ℕ)

/-- One threshold and payment schedule before selecting any finite
table at this index. Even the sampling exponents and the cutoff depths
may be supplied after choosing the coefficient field. -/
def WireCost.scalarTableGoal : Prop :=
  ∀ [Finite Z] (w : Regime) (R : ℝ)
    (_hc : ∀ z, (c z).demand = π (j z))
    (A : P.fields.E.calibration.Amplitudes)
    (_hu : ∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := r) (impose P π).fields.ok i (A.m i))
    (_hg : Tendsto (fun i => dyadic (A.m i) * Real.log (P.q.Z.fuel i).k)
      P.fields.L.toFilter atTop),
    ∃ δ : Z → ℝ, (∀ z, 0 < δ z) ∧ ∀ᶠ i in P.fields.L.toFilter,
      let k := (P.q.Z.fuel i).k
      let η := dyadic (A.m i)
      (∀ z, (c z).Paid (P.q.Z.fuel i) η (δ z)) ∧
      ∀ {L : Type} [Finite L] (p : L → Pool) (o : L → Extras) (t : Finset qbar),
        ∃ F : IntermediateField ℚ qbar, NumberField F ∧
          ∀ {K : Type} [Field K] (φ : K →+* qbar), (F : Set qbar) ⊆ Set.range φ →
            (t : Set qbar) ⊆ Set.range φ ∧
            ∃ b : ∀ l, BranchData (p l) (o l) φ,
              ∀ (l : L) (z : Z) (n : ℕ) (σ : qbar →+* ℂ) (β : ℝ),
                branchBound w.C (p l).tax n ≤ (c z).M → β ≤ w.βmax →
                (p l).w.s (arch σ) ≤ R * k ^ (β - η) →
                (p l).TestedData (o l) n k η σ φ
                  ((b l).branch (pitch k w.C β)) (c z).M

/-- The scalar table at one thermal index: the paid entries of `WireCost.outer`, the
order of the two depths and the margin `R < k ^ η` hold eventually, and at each such
index any finite table of pools, offsets and coefficients gets one common field from
`branchField`, over which `BranchData.tested` gives the field tests at the same price. -/
theorem WireCost.scalarTable : WireCost.scalarTableGoal P π c j := by
  intro _ w R hc A hu hg
  obtain ⟨δ, hd, h⟩ := WireCost.outer P π c j hc A hu
  have hk : Tendsto (fun i => (P.q.Z.fuel i).k) P.fields.L.toFilter atTop := P.q.Z.grows
  refine ⟨δ, hd, ?_⟩
  filter_upwards [h, hk.eventually_ge_atTop 2, hk.eventually (orderedDepths w),
    (Real.tendsto_exp_atTop.comp hg).eventually_gt_atTop R] with i hi h2 ho hR
  refine ⟨hi, ?_⟩
  intro L _ p o t
  obtain ⟨F, nf, hF⟩ := branchField p o t
  refine ⟨F, nf, ?_⟩
  intro K _ φ hφ
  obtain ⟨ht, ⟨b⟩⟩ := hF φ hφ
  refine ⟨ht, b, ?_⟩
  intro l z n σ β hM hβ hs
  have kpos : 0 < (P.q.Z.fuel i).k := by linarith
  have hR' : R < (P.q.Z.fuel i).k ^ dyadic (A.m i) := by
    rw [Real.rpow_def_of_pos kpos, mul_comm]
    exact hR
  have hlt : (p l).w.s (arch σ) < (P.q.Z.fuel i).k ^ β := by
    refine hs.trans_lt ?_
    calc R * (P.q.Z.fuel i).k ^ (β - dyadic (A.m i))
        < (P.q.Z.fuel i).k ^ dyadic (A.m i) * (P.q.Z.fuel i).k ^ (β - dyadic (A.m i)) :=
          mul_lt_mul_of_pos_right hR' (Real.rpow_pos_of_pos kpos _)
      _ = (P.q.Z.fuel i).k ^ β := by rw [← Real.rpow_add kpos]; ring_nf
  have order := ho β hβ
  exact (b l).tested (hi z) h2 hM order (aired_of_lower (by linarith) order le_rfl hlt)

end
end SectionConjecture.LogBound.SeedEstimates
