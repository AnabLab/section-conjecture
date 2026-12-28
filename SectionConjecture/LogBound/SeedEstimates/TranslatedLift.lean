import SectionConjecture.LogBound.SeedEstimates.MarkedFactorial
import SectionConjecture.LogBound.SeedEstimates.PreparedColumns
import SectionConjecture.LogBound.Scales.RetainedPair
import SectionConjecture.LogBound.JointPlan.Centres.NominatedLift
import SectionConjecture.LogBound.SeedEstimates.TranslatedTorusPair

/-!
# Factorial lift with a translated arc

Only the arc is tested in the locally chosen Betti coordinates.
The equation padding, ordinary test and main reading stay fixed.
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

/-- The geometric data at one lift. The fixed point labels enter the list
itself. The equations need only an embedding in the reserved slots. -/
def TranslatedLift (V G : FI) (J : Ranks.Hodge h d R)
    (B : Scales.Band) (q : Nat.Primes) (m : ℕ) (r : Pass D.1 H)
    (z : Fin h → C(H.Mark, ℂ)) (β θ : K₀) (hβ : β ≠ 0) (c : ℕ)
    (v : ℕ → L →+* ℂ) (i k : ℕ) (σ : ℝ) (pb pa : EmbeddingReturn D.1) (z₀ : Fin h → ℤ) : Prop :=
  ∃ (S : MarkedWires.Shape) (A₀ : HodgeData S J) (e : A₀.jets.equationGenerators.α ↪ G.α),
    A₀.jets.pointVariables = V ∧
    let A := onColumns G a.W A₀ e
    A.jets.atPlace (LiftPairing.place v i) ∧
    OrdinaryAt B k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding ∧
    ∃ (main : Location A false) (arc : Location A true) (hx : ∀ j, main.point j ≠ 0)
      (τ : K₀ →ₐ[ℚ] ℂ) (u : ℂˣ) (y' : A.outputVariables.α → ℂˣ) (L' : A.outputVariables.α → ℂ),
      main.inputScale = arc.inputScale ∧ main.inputScale = A.scales c ∧ main.theta = τ θ ∧
      ‖u.val‖ = Real.exp (-((k : ℝ) ^ σ)) ∧
      let y := chosenValues B q m k main hx (Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)) u
      p.ReadsAt pb (torusAt main tatePeriodUnit y
        (A.chosenOutputLog y (fun j => z j (r.lift pb.y))) (.inr 2) (.inr 5)) ∧
      p.TranslatedAt (PeriodFlags.translateGL d z₀) pa (torusAt arc tatePeriodUnit y' L' (.inr 2) (.inr 5))

end DisplayColumns

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
