import SectionConjecture.LogBound.SeedEstimates.JetAgreement
import SectionConjecture.LogBound.SeedEstimates.JetEndpoints
import SectionConjecture.LogBound.SeedEstimates.OutputCase
import SectionConjecture.LogBound.SeedEstimates.AdmissibleCharts

/-!
# Read the central jet in Betti coordinates

Use the inverse comparison at the actual point. The display is indexed
from 1 through R, whereas the original jet ends at 0. This includes
the two unbounded parts of the flag and the case of an empty row list.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization PeriodFlags Matrix
open FlagInterpolation (push)

variable {K : IntermediateField ℚ ℂ} {h d R : ℕ} {T : FlagData K h}
    {t : FrameData T d R}

/-- The displayed equations test the inverse image under the given
period matrix, using the same row array at every specialization. -/
theorem JetChart.mem_push {D : Desk K} (c : JetChart t D)
    {L : Type} [Field L] (φ : D.A →+* L) (g : GL (PeriodFlags.Ix h d R) L)
    (k : ℤ) (x : PeriodFlags.Ix h d R → L) :
    x ∈ push g.val (c.target φ) (k - R) ↔
      (∀ i : Fin R, k = (i.val : ℤ) + 1 →
        (rowsAt c.entry i).map φ *ᵥ ((g⁻¹).val *ᵥ x) = 0) ∧
      ((R : ℤ) < k → x = 0) := by
  by_cases low : k ≤ 0
  · have member : x ∈ push g.val (c.target φ) (k - R) := by
      rw [push_gl]
      change (g⁻¹).val *ᵥ x ∈ c.target φ (k - R)
      rw [c.top φ _ (by omega)]
      exact Submodule.mem_top
    exact iff_of_true member ⟨fun i hi => by omega, fun hk => by omega⟩
  by_cases high : (R : ℤ) < k
  · rw [push, c.bot φ _ (by omega : 0 < k - R), Submodule.map_bot, Submodule.mem_bot]
    exact ⟨fun hx => ⟨fun i hi => by omega, fun _ => hx⟩, fun hx => hx.2 high⟩
  let i : Fin R := ⟨(k - 1).toNat, by omega⟩
  have hi : k = (i.val : ℤ) + 1 := by dsimp [i]; omega
  have row : x ∈ push g.val (c.target φ) (k - R) ↔
      (rowsAt c.entry i).map φ *ᵥ ((g⁻¹).val *ᵥ x) = 0 := by
    rw [push_gl]
    change (g⁻¹).val *ᵥ x ∈ c.target φ (k - R) ↔ _
    rw [hi, c.step, LinearMap.mem_ker]
    rfl
  refine ⟨fun hx => ⟨?_, fun h => (high h).elim⟩, fun hx => row.mpr (hx.1 i hi)⟩
  intro j hj
  have e : j = i := Fin.ext (by omega)
  subst j
  exact row.mp hx

attribute [local instance] Clarity.holds

variable [Tangent.Current] {P : Desk K → Prop} {D₀ D : Subtype P}
    {N : Generators D₀} {B : Tests N} {s : LivePlan (admissible D₀ B.selection) D}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}

set_option maxHeartbeats 400000 in
/-- The single denominator is selected before any return, row or
vector. The selected ordinary inputs supply all the chart hypotheses. -/
theorem CentralPlan.jet_rows (p : CentralPlan (admissible D₀ B.selection) D Y (flag T d R) s)
    (c : JetChart t D.1) :
    ∃ a : D.1.A, a ≠ 0 ∧ ∀ z : EmbeddingReturn D.1, D.1.eval z.y a ≠ 0 →
      ∀ (k : ℤ) (x : PeriodFlags.Ix h d R → ℂ),
      x ∈ push (Y.P z.y).val (p.evaluate (D.1.eval z.y)) (k - R) ↔
        (∀ i : Fin R, k = (i.val : ℤ) + 1 →
          (rowsAt c.entry i).map (D.1.eval z.y) *ᵥ (((Y.P z.y)⁻¹).val *ᵥ x) = 0) ∧
        ((R : ℤ) < k → x = 0) := by
  obtain ⟨a, ha, eq⟩ := p.jet_open s.onChart c
  refine ⟨a, ha, fun z hz k x => ?_⟩
  rw [eq _ hz]
  exact c.mem_push _ _ _ _

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
