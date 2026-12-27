import SectionConjecture.LogBound.SeedEstimates.RequestVariation

/-!
# Antipodal flags on every mark of the ordered presentation

The two arms have the same pure weight. The ordered square cancels
that weight before any other dual or tensor is applied.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open HodgeMetric
open Transport Period Nonstandard Grid PadCalculus
open scoped LaurentSeries

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace GradePresentation

def Antipodal {n : FI} (A : GradePresentation n) : Prop :=
  ∀ y, IteratedPeriods.Antipodal A.V.B 0 (A.V.F y)

omit [Tangent.Current] in
theorem Antipodal.reindex {m n : FI} (e : m = n) {A : GradePresentation m}
    (h : A.Antipodal) : Antipodal (n := n) (e ▸ A) := by
  subst n
  exact h

omit [Tangent.Current] in
theorem Antipodal.unit : GradePresentation.unit.Antipodal :=
  fun _ => IteratedPeriods.Antipodal.unit Unit

omit [Tangent.Current] in
theorem Antipodal.dual {n : FI} {A : GradePresentation n} (h : A.Antipodal) :
    A.dual.Antipodal := by
  intro y
  have g := (h y).dual
  rw [neg_zero] at g
  exact g

omit [Tangent.Current] in
theorem Antipodal.tensor {m n : FI} {A : GradePresentation m} {B : GradePresentation n}
    (h : A.Antipodal) (k : B.Antipodal) : (A.tensor B).Antipodal := by
  intro y
  have g := (h y.l).tensor (k y.r)
  rw [add_zero] at g
  exact g

end GradePresentation

theorem Tests.Selected.period_good {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {w : DetectorData X Y} {f : Pass D.1 X.X.H} {a : Y.ι} {c : D.1.A}
    {r : Detector.Ray w f a c} (h : B.Selected D r) : Y.V.Good := by
  cases h with
  | @mk X f x m => exact ((B X f x).test m).bounded.good.periodVariation

theorem PairRequest.antipodal (r : PairRequest B E) (x : r.Arcs) :
    (r.presentation x).Antipodal := by
  intro y
  have good := r.selected.period_good
  have h := (good.vine_anti (y.l ())).tensor (good.vine_anti (y.r ())).dual
  rw [add_neg_cancel] at h
  exact h

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s} {a : q.Emission}

/-- Weight zero holds at every tuple of marks, independently of the
choice of arcs and the later choice of a generating line. -/
theorem Assembly.antipodal (u : Assembly q a) (x : q.Arcs) :
    (u.atArcs x).Antipodal := by
  induction u with
  | pair r => exact GradePresentation.Antipodal.reindex r.frame_eq (r.antipodal (x ()))
  | unit => exact GradePresentation.Antipodal.unit
  | dual _ ih => exact (ih x).dual
  | tensor _ _ ih jh =>
    exact (ih fun i => x (.inl i)).tensor (jh fun i => x (.inr i))

end Requests

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
