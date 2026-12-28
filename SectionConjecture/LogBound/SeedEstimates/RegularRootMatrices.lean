import SectionConjecture.LogBound.SeedEstimates.ActiveRoot
import SectionConjecture.LogBound.SeedEstimates.DormantRoot

/-!
# Fixed regular matrices for the two moving flags

On the active side retain the degree-zero coefficient of the entire
series frame on its principal open. On the dormant side use the
regular matrix obtained by spreading the finite flag. Both are
transported by the same period at each returned mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres.WireSide
open SeedCategory Pivot
open FlagInterpolation (push push_mul std Tape)
open scoped PowerSeries LaurentSeries

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}

def LivePlan.RegularRoot (s : LivePlan (admissible d B.selection) E)
    (T : EmbeddingReturn E.1 → Tape ℂ s.root.n.α) : Prop :=
  ∃ (x : E.1.A) (A : Matrix s.root.n.α s.root.n.α (Localization.Away x))
    (deg : s.root.n.α → ℤ), x ≠ 0 ∧
      ∀ (z : EmbeddingReturn E.1), E.1.eval z.y x ≠ 0 →
      ∀ ψ : Localization.Away x →+* ℂ,
        ψ.comp (algebraMap E.1.A (Localization.Away x)) = E.1.eval z.y →
        IsUnit (A.map ψ) ∧
        push ((s.root.shot z).P.val * A.map ψ) (std deg) = T z

set_option maxHeartbeats 400000 in
theorem LivePlan.regular_active (s : LivePlan (admissible d B.selection) E) :
    s.RegularRoot s.activeAtMark := by
  letI : TopologicalSpace (EmbeddingReturn E.1) := ⊥
  let _ : HodgeMetric.Rules := HodgeMetric.rules
  obtain ⟨l, _⟩ := Requests.walk_charts.{0,0} (B := B) s.plan s.allowed
  obtain ⟨x, hx, b, hf, _⟩ := s.plan.onOpen l
  let A := b.series.val.map (PowerSeries.constantCoeff :
    (Localization.Away x)⟦X⟧ →+* Localization.Away x)
  refine ⟨x, A, b.deg, hx, fun z _ ψ hψ => ?_⟩
  let U := GeneralLinearGroup.map (PowerSeries.map ψ) b.series
  let V := GeneralLinearGroup.map (PowerSeries.constantCoeff : ℂ⟦X⟧ →+* ℂ) U
  have val : A.map ψ = V.val := by
    ext i j
    change ψ (PowerSeries.constantCoeff (b.series.val i j)) =
      PowerSeries.constantCoeff (PowerSeries.map ψ (b.series.val i j))
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  have eq : (s.root.flag ℂ (E.1.eval z.y)).sp = framed V.val b.deg := by
    rw [← hψ, hf]
    exact ModuleFlag.sp_framed U b.deg
  rw [val]
  refine ⟨V.isUnit, ?_⟩
  rw [push_mul]
  exact congrArg (push (s.root.shot z).P.val) eq.symm

set_option maxHeartbeats 400000 in
theorem LivePlan.regular_dormant (s : LivePlan (admissible d B.selection) E) :
    s.RegularRoot (fun z => quiescent (s.root.shot z).H) := by
  have : IsNoetherianRing E.1.A := Algebra.FiniteType.isNoetherianRing E.1.E E.1.A
  let q : EmbeddingReturn E.1 := ⟨E.1.zero, E.1.zero, RingHom.id _, rfl⟩
  have hq : Function.Injective (E.1.eval q.y) := by
    change Function.Injective (E.1.eval E.1.zero)
    rw [Hall.eval, E.1.loc_zero]
    exact E.1.generic
  obtain ⟨x, A, deg, hx, read⟩ := (s.plan.dormantColumns s.returnCharts).frame_open q hq
  let ι := algebraMap E.1.A (Localization.Away x)
  refine ⟨x, A.map ι, deg, hx, fun z hz ψ hψ => ?_⟩
  have val : (A.map ι).map ψ = A.map (E.1.eval z.y) := by
    ext i j
    exact DFunLike.congr_fun hψ (A i j)
  rw [val]
  refine ⟨(read z hz).1, ?_⟩
  have idle : quiescent (s.root.shot z).H = (s.root.shot z).M.F := by
    rw [PointComparison.H, quiescent_mu]
  exact (read z hz).2.symm.trans idle.symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
