import SectionConjecture.LogBound.SeedEstimates.BeforeColdWindow
import SectionConjecture.LogBound.SeedEstimates.PairedLegControl
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Coordinates

/-!
# Transfer a moving frame along the constant cold change

Both frame bounds and endpoint differences pay a single constant,
fixed by the rational columns and independent of the path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.ColdCoordinates

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open Transport FlagInterpolation JointPlan.Centres.WireSide PeriodFlags
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {p : CentralPlan ok D X F s}
    {C : Matrix s.root.n J ℚ} (c : ColdCoordinates p C)

private def squareChange : Matrix J J ℂ :=
  c.q.β.map (algebraMap ℚ ℂ) * basisMap ℂ c.numbering.symm

private theorem square_unit : IsUnit c.squareChange := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  exact (mbij_mul (A := c.q.β.map (algebraMap ℚ ℂ))
    ⟨(injective_mulVec_map_iff ..).mpr (minj_of_leftInverse c.right),
      (surjective_mulVec_map_iff ..).mpr c.onto⟩ (mbij_basisMap c.numbering.symm)).1

def legFrame (M : BlockFrame s.root.n.α) : BlockFrame J where
  degree := M.degree ∘ c.numbering.symm
  mat := c.squareChange * M.mat.submatrix c.numbering.symm c.numbering.symm
  unit := c.square_unit.mul ((isUnit_submatrix_equiv _ _).mpr M.unit)

theorem legFrame_tape (M : BlockFrame s.root.n.α) :
    (c.legFrame M).tape = push (c.q.β.map (algebraMap ℚ ℂ)) M.tape := by
  let e := c.numbering
  have ht : push (basisMap ℂ e) (std M.degree) = std (M.degree ∘ e.symm) :=
    FilteredComparison.std_reindex M.degree e
  have perm : M.mat.submatrix e.symm e.symm * basisMap ℂ e = basisMap ℂ e * M.mat := by
    rw [mul_basisMap, basisMap_mul]
    ext i j
    simp
  change push (c.squareChange * M.mat.submatrix e.symm e.symm) (std (M.degree ∘ e.symm)) = _
  rw [← ht, push_mul, ← push_mul _ (basisMap ℂ e), perm, push_mul (basisMap ℂ e),
    ← push_mul c.squareChange (basisMap ℂ e)]
  have eq : c.squareChange * basisMap ℂ e = c.q.β.map (algebraMap ℚ ℂ) := by
    unfold squareChange
    rw [Matrix.mul_assoc, basisMap_symm_mul, Matrix.mul_one]
  rw [eq] <;> rfl

def legFactor : ℝ := max 1 (Fintype.card J * max ‖c.squareChange‖ ‖c.squareChange⁻¹‖)

theorem legFactor_ge : 1 ≤ c.legFactor := le_max_left ..

theorem legFrame_bounded {M : BlockFrame s.root.n.α} {B : ℝ} (h : M.Bounded B) :
    (c.legFrame M).Bounded (c.legFactor * B) := by
  let e := c.numbering.symm
  let A := c.squareChange
  let L := max ‖A‖ ‖A⁻¹‖
  have ha (i j) : ‖A i j‖ ≤ L := (norm_entry_le_entrywise_sup_norm A).trans (le_max_left ..)
  have hi (i j) : ‖A⁻¹ i j‖ ≤ L := (norm_entry_le_entrywise_sup_norm A⁻¹).trans (le_max_right ..)
  intro i j
  have hB := (norm_nonneg _).trans (h (e i) (e j)).1
  have le : Fintype.card J * (L * B) ≤ c.legFactor * B := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) hB
  change ‖(A * M.mat.submatrix e e) i j‖ ≤ _ ∧ ‖(A * M.mat.submatrix e e)⁻¹ i j‖ ≤ _
  rw [Matrix.mul_inv_rev, inv_submatrix_equiv]
  refine ⟨(NodeFrame.norm_mul_apply_le A (M.mat.submatrix e e) ha
    (fun i j => (h (e i) (e j)).1) i j).trans le, ?_⟩
  rw [mul_comm L B] at le
  exact (NodeFrame.norm_mul_apply_le (M.mat⁻¹.submatrix e e) A⁻¹
    (fun i j => (h (e i) (e j)).2) hi i j).trans le

theorem legFrame_diff {M N : BlockFrame s.root.n.α} {δ : ℝ}
    (h : ∀ i j, ‖M.mat i j - N.mat i j‖ ≤ δ) (i j : J) :
    ‖(c.legFrame M).mat i j - (c.legFrame N).mat i j‖ ≤ c.legFactor * δ := by
  let e := c.numbering.symm
  let A := c.squareChange
  let L := max ‖A‖ ‖A⁻¹‖
  have ha (i j) : ‖A i j‖ ≤ L := (norm_entry_le_entrywise_sup_norm A).trans (le_max_left ..)
  have le : Fintype.card J * (L * δ) ≤ c.legFactor * δ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) ((norm_nonneg _).trans (h (e i) (e j)))
  change ‖(A * M.mat.submatrix e e) i j - (A * N.mat.submatrix e e) i j‖ ≤ _
  rw [← Matrix.sub_apply, ← Matrix.mul_sub]
  exact (NodeFrame.norm_mul_apply_le A (M.mat.submatrix e e - N.mat.submatrix e e)
    ha (fun i j => h (e i) (e j)) i j).trans le

theorem legFrame_cost {h d R : ℕ} {S : FlagData K h} {t : FrameData S d R}
    {chart : JetChart t D.1} {M : EmbeddingReturn D.1 → BlockFrame s.root.n.α}
    {B : ℝ} {leg : C(unitInterval, D.1.Mark)} {v : EmbeddingReturn D.1}
    (cost : chart.LegCost (D := D) M B leg v) :
    chart.LegCost (D := D) (fun z => c.legFrame (M z)) (c.legFactor * B) leg v := by
  intro u hu i j
  rw [mul_assoc]
  exact c.legFrame_diff (M := M v) (N := M u) (cost u hu) i j

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.ColdCoordinates
