import SectionConjecture.LogBound.SeedEstimates.InputCharts
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorFlag

/-!
# The dormant de Rham frame at a geometric input

The gauge in a detector chart describes the Hodge filtration at the
original return. Its two adjacent rays need not have the same slope.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period SeedCategory GenericArcs Pivot
open FlagInterpolation (push std push_mul)

variable {R P I J : Type} [CommRing R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {φ : P → R →+* ℂ}
    {X : P → PointComparison I} {Y : P → PointComparison J}

/-- A single invertible de Rham frame over the chart ring, before
evaluation at any of the marked points. -/
def DormantFrame (φ : P → R →+* ℂ) (X : P → PointComparison I) : Prop :=
  ∃ (A : GL I R) (e : I → ℤ), ∀ p, (X p).M.F =
    push ((X p).P * GeneralLinearGroup.map (φ p) A).val (std e)

namespace DormantFrame

theorem plus (l : DormantFrame φ X) (r : DormantFrame φ Y) :
    DormantFrame φ (fun p => (X p).sum (Y p)) := by
  obtain ⟨A, u, a⟩ := l
  obtain ⟨B, v, b⟩ := r
  refine ⟨glSum (A, B), Sum.elim u v, fun p => ?_⟩
  change ((X p).M.sum (Y p).M).F = push (glSum ((X p).P, (Y p).P) *
    GeneralLinearGroup.map (φ p) (glSum (A, B))).val (std (Sum.elim u v))
  rw [map_glSum, ← map_mul]
  exact sum_F_push (a p) (b p)

theorem tensor (l : DormantFrame φ X) (r : DormantFrame φ Y) :
    DormantFrame φ (fun p => (X p).tensor (Y p)) := by
  obtain ⟨A, u, a⟩ := l
  obtain ⟨B, v, b⟩ := r
  refine ⟨glTens (A, B), fun z => u z.1 + v z.2, fun p => ?_⟩
  change ((X p).M.tens (Y p).M).F = push (glTens ((X p).P, (Y p).P) *
    GeneralLinearGroup.map (φ p) (glTens (A, B))).val (std (fun z => u z.1 + v z.2))
  rw [map_glTens, ← map_mul]
  exact tens_F_push (a p) (b p)

theorem dual (l : DormantFrame φ X) : DormantFrame φ (fun p => (X p).dual) := by
  obtain ⟨A, u, a⟩ := l
  refine ⟨glDual A, -u, fun p => ?_⟩
  change (X p).M.dual.F = push (glDual (X p).P *
    GeneralLinearGroup.map (φ p) (glDual A)).val (std (-u))
  rw [map_glDual, ← map_mul]
  exact dual_F_push (a p)

variable [Tangent.Current] {n : FI} {H : HodgeEstimate n}
    {j : P → EmbeddingReturn H.B.D}

theorem gauge (g : GaugeAt φ H j) : DormantFrame φ (fun p => H.shot (j p)) := by
  refine ⟨g.unit.unit, g.e, fun p => ?_⟩
  let z := (j p).y
  let U := GeneralLinearGroup.map (φ p) g.unit.unit
  have eq : U.val = g.g.map (H.B.base.pt (H.B.D.loc z)) := by
    ext a b
    exact DFunLike.congr_fun (g.returnAt p) ((sheet g.g) a b)
  have hu := U.isUnit
  rw [eq] at hu
  change (H.c.fiber z).F = push ((H.c.P z).val * U.val) (std g.e)
  rw [push_mul, eq, H.c.F, g.adapted _ hu]

end DormantFrame

theorem Seed.Charts.dormantFrame [Tangent.Current] {n : FI} {X : P → PointComparison n}
    {F : FlagFamily R n} {a : Seed R P n X F} (c : Seed.Charts φ a) :
    DormantFrame φ X := by
  induction c with
  | @pair _ _ _ g _ _ _ _ _ =>
    have h := DormantFrame.gauge g
    exact h.tensor h.dual
  | unit =>
    refine ⟨1, fun _ => 0, fun p => ?_⟩
    exact step_F_push 0 (PointComparison.unit.P * GeneralLinearGroup.map (φ p) 1)
  | plus _ _ l r => exact l.plus r
  | tensor _ _ l r => exact l.tensor r
  | dual _ l => exact l.dual

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
