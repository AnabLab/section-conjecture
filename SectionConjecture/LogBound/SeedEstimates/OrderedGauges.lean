import SectionConjecture.LogBound.SeedEstimates.DisplayGauges

/-!
# One gauge for measurements of one ordered probe

The weight of the displayed plan is already standard (PreparedJet.weight).
The two comparisons use the same permutation as the two flags.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid PadCalculus FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation hiding ht
open ScalarCopy.Labels (columns)

variable {m : FI}

local notation "J" => Ix.E (columns m)

/-- Choose the gauge and markers once for the probe. Every stage
matched to this weight then has both comparisons to this gauge. -/
theorem ordered_gauges (wt : m.α → ℤ) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [Fintype J] [DecidableEq J]
      {k : ★ℝ} (j : m.α ≃ J), Huge k →
      let μ := fun l => (wt (j.symm l) : ℝ) / 2
      ∃ H : GL J (★ℝ), ∃ E : Case J, Active.Markers k E μ ∧ GaugeClose (Subpower k) H E.D ∧
        ∀ {I : Type} [Fintype I] [DecidableEq I] (e : m.α ≃ I) (D : GL I (★ℝ)),
        Matches (Subpower k) (rootK k) (ModuleFlag.map (basisMap ℚ e) (std (-wt))) D →
        ComparisonGauge (Subpower k) D H ((basisMap (★ℤ) (j.symm.trans e).symm).map zReal) ∧
        ComparisonGauge (Subpower k) H D ((basisMap (★ℤ) (j.symm.trans e)).map zReal) := by
  eventually M =>
  intro _ _ _ _ k j hk μ
  have : Giant k := ⟨hk⟩
  let t := wt ∘ j.symm
  let H := weightDiag (-t) (rootK k)
  have mh : Matches (Subpower k) (rootK k) (std (-t)) H := matches_std _ _
  let X : Case J := ⟨std t, std t, H⟩
  obtain ⟨E, _, _, mark, close⟩ := JointPlan.ProbeState.markers_of_matches hk X t mh
  refine ⟨H, E, mark, close, ?_⟩
  intro I _ _ e D hD
  let a := j.symm.trans e
  have eq : ModuleFlag.map (basisMap ℚ a) (std (-t)) = ModuleFlag.map (basisMap ℚ e) (std (-wt)) := by
    rw [FilteredComparison.std_reindex, FilteredComparison.std_reindex]
    congr 1
    funext i
    simp [t, a]
  have fw : Maps (ModuleFlag.map (basisMap ℚ e) (std (-wt))) (std (-t)) (basisMap ℚ a.symm) := by
    rw [← eq]
    change FlagInterpolation.Maps (push (basisMap ℚ a) (std (-t))) (std (-t)) (basisMap ℚ a.symm)
    rw [← push_le, ← push_mul, basisMap_symm_mul, push_one]
  have bw : Maps (std (-t)) (ModuleFlag.map (basisMap ℚ e) (std (-wt))) (basisMap ℚ a) := by
    rw [← eq]
    exact Maps.to_push
  simpa only [basisMap_map] using And.intro (hD.gaze mh (rootK_ge_one k) fw)
    (mh.gaze hD (rootK_ge_one k) bw)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
