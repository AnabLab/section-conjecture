import SectionConjecture.LogBound.SeedEstimates.LogPrimitive
import SectionConjecture.LogBound.TorusExpansion.SamplePrimitive

/-!
# Locations using the returned desk expansion

Use the returned logarithm itself on the sampled side, and choose
a primitive only on the common side. The two lists of all point
variables can differ away from the designated torus and Lie slots.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open PeriodFlags MvPowerSeries JointPlan.Centres TorusSamples

variable {K : IntermediateField ℚ ℂ} {h d R : ℕ} {S : FlagData K h}
    {t : FrameData S d R} {D : Desk K} (c : JetChart t D)
    {sh : MarkedWires.Shape} {J : Ranks.Hodge h d R}

local notation "Series" => MvPowerSeries (Fin h) ℂ

set_option maxHeartbeats 400000 in
theorem returned_locations
    (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l)) :
    ∃ s : D.A, s ≠ 0 ∧ ∀ φ : D.A →+* ℂ, φ s ≠ 0 →
      ∃ ρ : D.A →+* Series, constantCoeff.comp ρ = φ ∧
        (∀ j, ρ (c.entry (.inl j)) = C (φ (c.entry (.inl j))) + (X j : Series)) ∧
        ∀ (A : HodgeData sh J) {V : Type} {slots : (Fin h ⊕ Fin h) ↪ V}
          (b : Reserved.Sample slots) (x : A.jets.pointVariables.α → ℂ),
        (∀ l, x (A.jets.torusAndLie (.inr l)) = b.point (slots (.inr l))) →
        (∀ i, A.jets.displacement (A.jets.torusAndLie i) = b.delta (slots i)) →
        ∀ {a : ℕ}, 0 < a → ∀ {θ : ℂ}, θ ≠ 0 →
        ∀ (z : Fin h → ℂ) (inv : Bool → Matrix (Fin h) (Fin h) ℂ),
          ∃ (Z : Fin h → Series) (p : Location A false) (q : Location A true),
            (∀ l, constantCoeff (Z l) = z l) ∧
            (∀ j l, jetPartial j (Z l) = ρ (c.logEntry j l)) ∧
            p.inputScale = q.inputScale ∧ p.inputScale = A.scales a ∧
            p.theta = θ ∧ q.theta = b.time ∧ p.point = A.jets.common ∧ q.point = x ∧
            p.inversePeriods = inv false ∧ q.inversePeriods = inv true ∧
            (∀ i l, logJet i (Z l) = p.log i l) ∧ ∀ i l, logJet i (b.restored l) = q.log i l := by
  obtain ⟨s, hs, all⟩ := c.logs_on_open closed
  refine ⟨s, hs, fun φ reg => ?_⟩
  obtain ⟨ρ, _, atZero, chart, get⟩ := all φ reg
  refine ⟨ρ, atZero, chart, ?_⟩
  intro A V slots b x hx hδ a ha θ hθ z inv
  obtain ⟨Z, hZ, dZ⟩ := (get z).exists
  let Y : Bool → Fin h → Series := fun u => if u then b.restored else Z
  obtain ⟨p, q, loc⟩ := exists_primitive_locations A ha hθ b.ne_zero x Y inv
    (fun j l => jetPartial j (b.log l)) b.restored_partial
    (fun l => by rw [hx]; exact b.restored_zero l)
    (fun l => by simpa only [hδ] using b.arcVelocity l)
  exact ⟨Z, p, q, hZ, dZ, loc⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
