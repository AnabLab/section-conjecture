import SectionConjecture.LogBound.SeedEstimates.DisplayCast
import SectionConjecture.LogBound.SeedEstimates.CoordinateGoals
import SectionConjecture.LogBound.JointPlan.Centres.WeightMarkers
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Coordinates

/-!
# Both comparisons with a weight-adapted display

The rational weight of the moving expression and one fixed adapted
integral basis determine both directions of the comparison. The markers
are the half weights before the common shift of the band.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid PadCalculus FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation hiding ht
open ScalarCopy.Labels (columns)

variable {m : FI}

private theorem display_weight (W : ModuleFlag ℚ m) (wt : m.α → ℤ) (g : GL m.α ℤ)
    (adapt : W.map (g.val.map (Int.castRingHom ℚ)) = std (-wt))
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (j : m.α ≃ J) (e : m.α ≃ I) :
    let f := (g.val.map (Int.castRingHom ℚ)).submatrix j.symm e.symm
    let b := (g⁻¹.val.map (Int.castRingHom ℚ)).submatrix e.symm j.symm
    let A := W.map (basisMap ℚ e)
    let B : ModuleFlag ℚ J := std (-(wt ∘ j.symm))
    Maps A B f ∧ Maps B A b := by
  intro f b A B
  have eq : A.map f = B := by
    have h : f.submatrix j e = g.val.map (Int.castRingHom ℚ) := by
      ext
      simp [f]
    unfold A
    rw [coordinates_map e j, h, adapt, FilteredComparison.std_reindex]
    rfl
  have inv : b * f = 1 := by
    unfold b f
    rw [submatrix_mul_equiv _ _ _ j.symm _, ← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one _ (map_zero _) (map_one _)]
    ext a c
    simp [Matrix.one_apply]
  rw [← eq]
  refine ⟨Maps.to_push, ?_⟩
  change Maps (push f A) A b
  rw [← push_le, ← push_mul, inv, push_one]

local notation "J" => Ix.E (columns m)

/-- From the matched weight of the evaluated root, obtain its displayed
gauge together with both comparisons and the same dyadic markers. -/
theorem display_gauges (W : ModuleFlag ℚ m) (wt : m.α → ℤ) (g : GL m.α ℤ)
    (adapt : W.map (g.val.map (Int.castRingHom ℚ)) = std (-wt)) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [Fintype J] [DecidableEq J] {I : Type}
      [Fintype I] [DecidableEq I] {k : ★ℝ} (j : m.α ≃ J) (e : m.α ≃ I), Coordinates m j →
      ∀ D : GL I (★ℝ), Huge k → Matches (Subpower k) (rootK k) (W.map (basisMap ℚ e)) D →
      let f := toTable (m := m) g (j.symm.trans e).symm
      let b := fromTable (m := m) g (j.symm.trans e).symm
      let μ := fun l => (wt (j.symm l) : ℝ) / 2
      ∃ H : GL J (★ℝ), ∃ E : Case J,
        ComparisonGauge (Subpower k) D H (f.map zReal) ∧
        ComparisonGauge (Subpower k) H D (b.map zReal) ∧
        Active.Markers k E μ ∧ GaugeClose (Subpower k) H E.D := by
  eventually M =>
  intro _ _ _ _ I _ _ k j e hj D hk hD f b μ
  have : Giant k := ⟨hk⟩
  let t := wt ∘ j.symm
  let H := weightDiag (-t) (rootK k)
  have mh : Matches (Subpower k) (rootK k) (std (-t)) H := matches_std _ _
  let X : Case J := ⟨std t, std t, H⟩
  obtain ⟨E, _, _, mark, close⟩ := JointPlan.ProbeState.markers_of_matches hk X t mh
  obtain ⟨hf, hb⟩ := display_weight W wt g adapt j e
  obtain ⟨cf, cb⟩ := ‡(table_casts (m := m) g) j e hj
  refine ⟨H, E, ?_, ?_, mark, close⟩
  · rw [cf]
    exact hD.gaze mh (rootK_ge_one k) hf
  · rw [cb]
    exact mh.gaze hD (rootK_ge_one k) hb

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
