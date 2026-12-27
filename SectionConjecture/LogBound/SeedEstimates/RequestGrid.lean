import SectionConjecture.LogBound.SeedEstimates.GridPairing
import SectionConjecture.LogBound.SeedEstimates.RequestVariation

/-!
# One grid event for the ordered plan

Use the maximum taken before choosing the grid. The resulting event
covers all regions and all choices of arcs at every fuel occurrence.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open LimitStates Schanuel Filter Topology HodgeBounds HodgeState
open Transport Period Transport.PeriodCalibration MumfordTate.Spec
open scoped LaurentSeries Grid Alphabet

universe z v

variable [Tangent.Current] [OriginalSpaceLaws] [Arena.Facts]
    {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    {N : Generators d} {B : Tests N}

/-- The pairing estimate at the full product rank. No choice of a
particular embedding, return, grade or region precedes the event. -/
theorem plan_grid {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s)
    (n : ℕ) (bound : ∀ c, (at_code.{z,v} p h c).2.fee ≤ n) :
    ∀ {α : Type} {k : α → ℝ} {a : ∀ j, ThermalData (k j)}
      {U : Ultrafilter α} {grows : Tendsto k U atTop} {M : ℕ} {t : Therm}
      {W : Square (sequence a grows).B t} {s : ℕ → ℝ} {b : Bond},
      n < M → PeriodBounds.Grid.All (sequence a grows).K M s b W →
      ∀ {η : α → ℝ}, (∀ j, 0 < η j) → Tendsto η U (𝓝 0) →
      (∀ᶠ j in U, ∀ l : ℤ, l.natAbs < M →
        Protocol.edgeH (Vec.line W j 0) l ≤ (η j)^2 * (Real.log (k j) / k j)) →
      ∀ (r : ℕ) {D ε : ℝ}, (∀ j ≤ n, s j + 1 ≤ D) → 0 < ε →
      ∀ᶠ j in U, ∀ (c : p.tree.Code) (R : Region) (x : (requests.{z,v} p h c).Arcs),
        let u := (at_code.{z,v} p h c).2
        PairingBounds ⟨(p.tree.input c).2.n, R⟩ (u.atArcs x).V.B
          (a := a j) (Vec.line W j 0) D (ε * η j) r := by
  intro α k a U grows M t W s b wide grid η pos small edge r D ε speed he
  filter_upwards [grid_pairing grid pos small edge n r speed he] with j paid
  intro c R x u
  have bnd := (u.bright_at x).1
  exact paid ⟨(p.tree.input c).2.n, R⟩ (bnd.rank.trans (bound c)) (u.atArcs x).V.B
    ((bnd.width.trans (bound c)).trans_lt wide)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
