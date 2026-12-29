module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Logarithms
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
import all OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.DualFactor

/-!
# The three ordinary maps for removing a constant dual factor

For #2721, trperiod 1129–1155. Use the calculation of OAI,
FormalDetection/DualFactor.lean (openai/math 25d68c071b48, Apache-2.0),
in a single marked panel. The logarithm of the left factor is retained
by every map, including the right unitor.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

@[expose] public noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open MatrixApprox
open scoped LaurentSeries Kronecker

variable {H : Hall} {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [DecidableEq L] [Fintype L]

omit [DecidableEq J] in
/-- Field calculation for the three successive maps of the paired flag. -/
theorem remove_dual {K : Type} [Field K] {F G : ModuleFlag K I}
    {π : Matrix J I K} {u : Matrix J Unit K} (hf : F.Good) (hg : Antitone G)
    (epi : Function.Surjective π.mulVec) (h : (F.map π).comap u = ModuleFlag.jump 0) :
    let D := (G.tensor (dualF F)).comap ((1 : Matrix I I K) ⊗ₖ πᵀ)
    let E := D.map ((1 : Matrix I I K) ⊗ₖ uᵀ)
    E.map (basisMap K (Equiv.prodPUnit _)) = G :=
  RealizationRules.peelF hf hg epi h

/-- The tensor with the dual in the actual logarithmic coordinates. -/
def pairedPanel (Z : LogPanel H I) (U : LogPanel H J) : LogPanel H (I × J) where
  V := Z.V.tensor U.V.dual
  N := Z.N ⊗ₖ 1 + 1 ⊗ₖ (-U.Nᵀ)
  nil := (nilExp_tensor Z.nil (nil_transpose U.nil).neg).1

variable (Z : LogPanel H I) {U : LogPanel H J} {V : LogPanel H L}

/-- Return on the paired panel in precisely the product frame. -/
theorem pairedPanel_shot (U : LogPanel H J) (p : EmbeddingReturn H) :
    (pairedPanel Z U).shot p = (Z.shot p).tensor (U.shot p).dual := by
  rw [LogPanel.shot, pairedPanel, EmbeddingReturn.shot_tensor, EmbeddingReturn.shot_dual]
  rfl

/-- Use the transpose of each given panel matrix on the second factor. -/
theorem pairedPanel_map {b : Matrix L J ℚ} {d : Matrix L J H.A}
    (h : U.LogPanelMap V b d) :
    (pairedPanel Z V).LogPanelMap (pairedPanel Z U)
      ((1 : Matrix I I ℚ) ⊗ₖ bᵀ) ((1 : Matrix I I H.A) ⊗ₖ dᵀ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨g, rfl, rfl⟩ := h.panel
    exact ⟨(Panel.Map.id Z.V).tensor g.dual, rfl, rfl⟩
  · simp only [pairedPanel, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, ← transpose_mul, h.log]

omit [DecidableEq I] [Fintype I] in
private theorem right_unit_entries {R : Type} [CommRing R] (A : Matrix I I R) :
    ReindexedEntries (Equiv.prodPUnit _) (A ⊗ₖ (1 : Matrix Unit Unit R)) A := by
  rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩
  simp

private theorem right_unit_panel (U : Panel 2 H I) :
    (U.tensor (Panel.tate 2 H 0).dual).ReindexedSystem U (Equiv.prodPUnit _) where
  rail := {
    tr := fun _ _ _ => by
      simp only [Panel.tensor_toRail, Panel.dual_toRail, Panel.tate, Panel.powers_toRail,
        HodgeSystem.tensor_toArithmeticSystem, HodgeSystem.dual_toArithmeticSystem,
        HodgeSystem.powers_toRod, ArithmeticSystem.tensor_tr, ArithmeticSystem.dual_tr,
        ArithmeticSystem.powers_tr, zpow_zero, map_one, glTens_val, Units.val_one]
      exact right_unit_entries _
    action := fun _ _ => by
      simp only [Panel.tensor_toRail, Panel.dual_toRail, Panel.tate, Panel.powers_toRail,
        HodgeSystem.tensor_fiber, HodgeSystem.dual_fiber, HodgeSystem.powers_fiber,
        MHS.tens_action, MHS.dual_action, glTens_val, neg_zero]
      rw [show MHS.step Unit 0 = MHS.unit from rfl, MHS.unit_action, map_one, Units.val_one]
      exact right_unit_entries _
  }
  period _ := by
    simp only [Panel.tensor_P, Panel.dual_P, Panel.tate, Panel.powers_P, neg_zero,
      zpow_zero, map_one, glTens_val, Units.val_one]
    exact right_unit_entries _

/-- The last arrow is the genuine right unit map on the given logarithmic panel. -/
theorem pairedPanel_unit :
    (pairedPanel Z (.plain (Panel.tate 2 H 0))).LogPanelMap Z
      (basisMap ℚ (Equiv.prodPUnit I)) (basisMap H.A (Equiv.prodPUnit I)) := by
  refine ⟨⟨(right_unit_panel Z.V).map, rfl, rfl⟩, ?_⟩
  simp only [pairedPanel, LogPanel.plain, transpose_zero, neg_zero, kronecker_zero, add_zero]
  exact (right_unit_entries Z.N).square

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
