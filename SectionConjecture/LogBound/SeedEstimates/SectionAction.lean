import SectionConjecture.LogBound.SeedEstimates.RouteSection

/-!
# Cut actions on the actual arithmetic paths

Trmark 188–211. A square on all embedding returns determines a
square on the whole desk. For an image it is the projection that
intertwines. For a subobject it is the inclusion.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Motion.RouteSection

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems

variable {H : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (d : RouteSection I J) (X : ArithmeticSystem 2 H I)

local notation "P₀" => Matrix.map d.proj (Int.castRingHom ℚ_[2])
local notation "Q₀" => Matrix.map d.incl (Int.castRingHom ℚ_[2])

omit [DecidableEq I] [Fintype J] in
private theorem cut_split : (P₀) * (Q₀) = 1 := by
  rw [← Matrix.map_mul, d.split, Matrix.map_one _ (map_zero _) (map_one _)]

/-- Compose in either orientation at a split vertex. -/
theorem compatible_of_projection (Y : EmbeddingReturn H → GL J ℚ_[2])
    (h : ∀ q : EmbeddingReturn H, (P₀) * (X.tr q.x q.y q.route).val = (Y q).val * (P₀)) :
    d.Compatible X ∧ ∀ q : EmbeddingReturn H, d.cut (X.tr q.x q.y q.route).val = (Y q).val := by
  have eq (q : EmbeddingReturn H) : d.cut (X.tr q.x q.y q.route).val = (Y q).val := by
    rw [cut, h, Matrix.mul_assoc, cut_split, Matrix.mul_one]
  refine ⟨?_, eq⟩
  intro s t u r v
  obtain ⟨q, e⟩ := route_return t u v
  rw [X.tr_trans, Units.val_mul, e X, eq]
  unfold cut
  rw [← Matrix.mul_assoc, h]
  simp only [Matrix.mul_assoc]

/-- Composition with the same inclusion at the intermediate mark. -/
theorem compatible_of_inclusion (Y : EmbeddingReturn H → GL J ℚ_[2])
    (h : ∀ q : EmbeddingReturn H, (X.tr q.x q.y q.route).val * (Q₀) = (Q₀) * (Y q).val) :
    d.Compatible X ∧ ∀ q : EmbeddingReturn H, d.cut (X.tr q.x q.y q.route).val = (Y q).val := by
  have eq (q : EmbeddingReturn H) : d.cut (X.tr q.x q.y q.route).val = (Y q).val := by
    rw [cut, Matrix.mul_assoc, h, ← Matrix.mul_assoc, cut_split, Matrix.one_mul]
  refine ⟨?_, eq⟩
  intro s t u r v
  obtain ⟨q, e⟩ := route_return s t r
  rw [X.tr_trans, Units.val_mul, e X, eq]
  unfold cut
  simp only [Matrix.mul_assoc, h]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Motion.RouteSection
