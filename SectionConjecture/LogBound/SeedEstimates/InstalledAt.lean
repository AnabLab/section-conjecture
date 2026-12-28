import SectionConjecture.LogBound.SeedEstimates.InstalledLift

/-!
# Installed locations before forgetting the original equation columns

The unpadded Hodge datum and the actual embedding of its equations
remain parameters, so a later test can use the whole displacement
and the generators of the original row.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Transport Function JointPlan.Centres JointPlan.Centres.WireSide
open JointPlan.Centres.Restriction MarkedWires Equations.Jet MeasuredFlags Filter
open FactorialColumns (onColumns torusAt chosenValues factorialAllowance eventually_marked_factorial)
open scoped Alphabet

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D Y F s} (a : DisplayColumns p)
    {H : Hall} {K₀ : Type} [Field K₀] [NumberField K₀]
    {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]

namespace DisplayColumns

open FactorialColumns (sampledValues terminalValues)

/-- The two installed locations on one specified Hodge datum. -/
def InstalledAt {G : FI} {J : Ranks.Hodge h d R} {S : MarkedWires.Shape}
    (A₀ : HodgeData S J) (e : A₀.jets.equationGenerators.α ↪ G.α)
    (B : Scales.Band) (q : Nat.Primes) (m : ℕ) (r : Pass D.1 H)
    (z : Fin h → C(H.Mark, ℂ)) (β θ : K₀) (hβ : β ≠ 0) (c : ℕ)
    (v : ℕ → L →+* ℂ) (i k : ℕ) (σ : ℝ) (pb pa : EmbeddingReturn D.1) (z₀ : Fin h → ℤ)
    (τ : K₀ →ₐ[ℚ] ℂ) (u : ℂˣ) (time : ℂ) {U : Type} (sample : U → ℂ) (cb ca : Fin h → ℂ) : Prop :=
    let A := onColumns G a.W A₀ e
    A.jets.atPlace (LiftPairing.place v i) ∧
    OrdinaryAt B k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding ∧
    ∃ (main : Location A false) (arc : Location A true) (hx : ∀ j, main.point j ≠ 0)
      (ha : ∀ j, arc.point j ≠ 0),
      main.inputScale = arc.inputScale ∧ main.inputScale = A.scales c ∧
      main.theta = τ θ ∧ arc.theta = time ∧
      main.point = A.jets.common ∧ HEq arc.point sample ∧ ‖u.val‖ = Real.exp (-((k : ℝ) ^ σ)) ∧
      let value := Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)
      let y := chosenValues B q m k main hx value u
      let y' := terminalValues true (sampledValues B q m k arc ha value u)
      p.ReadsAt pb (torusAt main tatePeriodUnit y
        (A.chosenOutputLog y (fun j => z j (r.lift pb.y))) (.inr 2) (.inr 5)) ∧
      p.TranslatedAt (PeriodFlags.translateGL d z₀) pa (torusAt arc tatePeriodUnit y'
        (A.chosenOutputLog y' (fun j => z j (r.lift pa.y))) (.inr 2) (.inr 5)) ∧
      (∀ j, cb j = (y (A.endpointSlot j)).val) ∧
      (∀ j, ca j = (y' (A.endpointSlot j)).val) ∧
      let M := Real.exp ((k : ℝ) ^ σ)
      (‖time‖ ≤ M ∧ ‖time⁻¹‖ ≤ M) ∧
        ∀ i, ‖arc.point i‖ ≤ M ∧ ‖(arc.point i)⁻¹‖ ≤ M

end DisplayColumns

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
