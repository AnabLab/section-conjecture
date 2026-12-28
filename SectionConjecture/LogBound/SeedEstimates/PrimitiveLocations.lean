import SectionConjecture.LogBound.SeedEstimates.LogPrimitive
import SectionConjecture.LogBound.JointPlan.Centres.ArcPrimitive

/-!
# The two logarithm branches at prescribed marked evaluations

Choose the open before the two evaluations. After expanding the
regular entries, a velocity comparison along the given displacement
suffices for the arc equation. The common logarithm may have any
prescribed value. Both sides have the same input scaling.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open PeriodFlags MvPowerSeries JointPlan.Centres

variable {K : IntermediateField ℚ ℂ} {h d R : ℕ} {S : FlagData K h}
    {t : FrameData S d R} {D : Desk K} (c : JetChart t D)
    {sh : MarkedWires.Shape} {J : Ranks.Hodge h d R}

local notation "Series" => MvPowerSeries (Fin h) ℂ

set_option maxHeartbeats 400000 in
/-- The same pair of series supplies the connection comparison and
every jet at the two locations. Only the arc velocity uses the sampled
displacement series. -/
theorem primitive_locations
    (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l)) :
    ∃ s : D.A, s ≠ 0 ∧ ∀ φ : Bool → D.A →+* ℂ, (∀ u, φ u s ≠ 0) →
      ∃ ρ : Bool → D.A →+* Series,
        (∀ u, constantCoeff.comp (ρ u) = φ u) ∧
        (∀ u j, ρ u (c.entry (.inl j)) = C (φ u (c.entry (.inl j))) + (X j : Series)) ∧
        ∀ (A : HodgeData sh J) {a : ℕ}, 0 < a → ∀ {θ t₀ : ℂ}, θ ≠ 0 → t₀ ≠ 0 →
        ∀ (x : A.jets.pointVariables.α → ℂ) (inv : Bool → Matrix (Fin h) (Fin h) ℂ)
          (z : Bool → Fin h → ℂ), (∀ l, z true l = x (A.jets.torusAndLie (.inr l)) - 1) →
          ArcVelocity A.jets.torusAndLie A.jets.displacement (fun j l => ρ true (c.logEntry j l)) →
          ∃ (Z : Bool → Fin h → Series) (p : Location A false) (q : Location A true),
            (∀ u l, constantCoeff (Z u l) = z u l) ∧
            (∀ u j l, jetPartial j (Z u l) = ρ u (c.logEntry j l)) ∧
            p.inputScale = q.inputScale ∧ p.inputScale = A.scales a ∧
            p.theta = θ ∧ q.theta = t₀ ∧ p.point = A.jets.common ∧ q.point = x ∧
            p.inversePeriods = inv false ∧ q.inversePeriods = inv true ∧
            (∀ i l, logJet i (Z false l) = p.log i l) ∧ ∀ i l, logJet i (Z true l) = q.log i l := by
  obtain ⟨s, hs, all⟩ := c.logs_on_open closed
  refine ⟨s, hs, fun φ reg => ?_⟩
  choose ρ _inj atZero chart get using fun u => all (φ u) (reg u)
  refine ⟨ρ, atZero, chart, ?_⟩
  intro A a ha θ t₀ hθ ht x inv z hz speed
  choose Z hZ dZ using fun u => (get u (z u)).exists
  obtain ⟨p, q, loc⟩ := exists_primitive_locations A ha hθ ht x Z inv
    (fun j l => ρ true (c.logEntry j l)) (dZ true)
    (fun l => (hZ true l).trans (hz l)) speed
  exact ⟨Z, p, q, hZ, dZ, loc⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
