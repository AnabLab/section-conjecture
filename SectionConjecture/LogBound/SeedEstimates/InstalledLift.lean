import SectionConjecture.LogBound.SeedEstimates.TranslatedLift
import SectionConjecture.LogBound.JointPlan.Centres.TerminalValues

/-!
# Prescribed arithmetic and arc outputs at a translated lift

Use the embedding and the phased power supplied by the physical
marking. The terminal arc uses every sampled coordinate, its own
time and the same factorial. Only its shutter changes at the junction.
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

/-- The ordinary coefficient field, sample time and powered ramp are
parameters. They are not selected again in the factorial reading. -/
def InstalledLift (V G : FI) (J : Ranks.Hodge h d R)
    (B : Scales.Band) (q : Nat.Primes) (m : ℕ) (r : Pass D.1 H)
    (z : Fin h → C(H.Mark, ℂ)) (β θ : K₀) (hβ : β ≠ 0) (c : ℕ)
    (v : ℕ → L →+* ℂ) (i k : ℕ) (σ : ℝ) (pb pa : EmbeddingReturn D.1) (z₀ : Fin h → ℤ)
    (τ : K₀ →ₐ[ℚ] ℂ) (u : ℂˣ) (time : ℂ) {U : Type} (sample : U → ℂ) (cb ca : Fin h → ℂ) : Prop :=
  ∃ (S : MarkedWires.Shape) (A₀ : HodgeData S J) (e : A₀.jets.equationGenerators.α ↪ G.α),
    A₀.jets.pointVariables = V ∧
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

set_option maxHeartbeats 400000 in
theorem InstalledLift.translated {V G : FI} {J : Ranks.Hodge h d R}
    {B : Scales.Band} {q : Nat.Primes} {m : ℕ} {r : Pass D.1 H}
    {z : Fin h → C(H.Mark, ℂ)} {β θ : K₀} {hβ : β ≠ 0} {c : ℕ}
    {v : ℕ → L →+* ℂ} {i k : ℕ} {σ : ℝ} {pb pa : EmbeddingReturn D.1} {z₀ : Fin h → ℤ}
    {τ : K₀ →ₐ[ℚ] ℂ} {u : ℂˣ} {time : ℂ} {U : Type} {sample : U → ℂ} {cb ca : Fin h → ℂ}
    (g : a.InstalledLift V G J B q m r z β θ hβ c v i k σ pb pa z₀ τ u time sample cb ca) :
    a.TranslatedLift V G J B q m r z β θ hβ c v i k σ pb pa z₀ := by
  obtain ⟨S, A₀, e, fixed, place, ordinary, main, arc, hx, ha, scales, scale, ht, _, _, _, norm,
    first, second, _⟩ := g
  let A := onColumns G a.W A₀ e
  let y' := terminalValues true (sampledValues B q m k arc ha
    (Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)) u)
  exact ⟨S, A₀, e, fixed, place, ordinary, main, arc, hx, τ, u, y',
    A.chosenOutputLog y' (fun j => z j (r.lift pa.y)), scales, scale, ht, norm, first, second⟩

end DisplayColumns

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
