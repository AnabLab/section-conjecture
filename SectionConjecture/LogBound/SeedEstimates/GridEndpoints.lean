import SectionConjecture.LogBound.SeedEstimates.MarkerBank
import SectionConjecture.LogBound.SeedEstimates.UnitCapacityBound

/-!
# Both anchor tests on the grid of the moving family

Trcal 114–189. Keep the home coordinates of the issued grade on
the unshifted grid. The dyadic component of its marking is free:
the action on arithmetic labels takes place after these tests.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.SeedEstimates.HodgeState

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence PeriodBounds
open Filter Topology Schanuel Schanuel.CAT Schanuel.MovingFlags
open Circuit Arena SurfaceMetric SurfaceEnergy LimitStates HodgeBounds
open HodgeBounds.ShearCalibration HodgeBounds.AnnularComparison
open Transport Transport.PeriodCalibration
open scoped Grid Alphabet

variable [OriginalSpaceLaws] [Arena.Facts] {α : Type} {k : α → ℝ}
    {a : ∀ i, ThermalData (k i)} {U : Ultrafilter α} {grows : Tendsto k U atTop}
    {N : ℕ} {t : Therm} {W : Square (sequence a grows).B t}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I} {E : ArchChart b}

/-- The two unshifted endpoint bounds of a traversal, on one
neighbourhood for all positive tolerances. The actual smooth marking
can vary across addresses, replicas and phases. -/
theorem grid_endpoints (grid : GridBounds (sequence a grows).K N W)
    (punctured : P.Punctured) (plays : E.Plays N) {s : Set T} (hs : IsCompact s) (D : ℝ) :
    ∃ u ∈ 𝓝ˢ s, ∀ r > 0, ∀ᶠ i in U, ∀ K : Region,
      width (Keys I K) ≤ D * Real.log (k i) →
        ∀ x, P.base x ∈ u → P.Admits D (k i) x →
        ∀ v : Smooth I, v.B = E.B x → v.F = E.F x →
          let w : GridW (a i) t := Vec.line W i 0
          t.width * √(width (AllReal (fun _ : Unit => I) → Word (K.high 0))) ≤
            dist (home w v K) ((a i).c.fuel.A.anchor _ t.l) +
              t.width * (r * √(Real.log (k i))) ∧
          t.width * √(width (AllReal (fun _ : Unit => I) → Word (K.low 0))) ≤
            dist (home w v K) ((a i).c.fuel.A.anchor _ t.u) +
              t.width * (r * √(Real.log (k i))) := by
  obtain ⟨u, hu, h⟩ := Anchor.endpoints UnitCapacityBound.exists_unit_capacity_bound
    grid punctured plays hs D
  refine ⟨u, hu, fun r hr => ?_⟩
  filter_upwards [h r 1 hr one_pos] with i hi K hK x hx hx' v hB hF
  have h₀ := (hi K hK).2 x hx hx'
  unfold home Smooth.roll
  rw [hB, hF]
  exact h₀

end
end SectionConjecture.LogBound.SeedEstimates.HodgeState
