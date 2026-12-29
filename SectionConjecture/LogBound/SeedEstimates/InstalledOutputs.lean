import SectionConjecture.LogBound.SeedEstimates.InstalledLift
import SectionConjecture.LogBound.SeedEstimates.TestedLift

/-!
# Keeping the actual two outputs in the nomination

A single constructor records the two locations on the same padded list.
Both readings use their marked logarithms. The ramp and the embedding
are parameters, so applying the test to a block retains the original
choices even after the block has been nominated.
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

/-- The two locations and extensions use the same padded list and the given sampled point. -/
inductive InstalledOutputs (V G W : FI) (h d R : ℕ) (B : Scales.Band) (q : Nat.Primes)
    (m k : ℕ) (σ : ℝ) (value u : ℂˣ) (c : ℕ) (commonTime arcTime : ℂ)
    {U : Type} (sample : U → ℂ) (cb ca zb za : Fin h → ℂ) :
    ∀ {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A : HodgeData S J)
      (l : Location A false) (r : Location A true), Extension l → Extension r → Prop where
  | pair {S : MarkedWires.Shape} {J : Ranks.Hodge h d R}
      (A₀ : HodgeData S J) (e : A₀.jets.equationGenerators.α ↪ G.α)
      (fixed : A₀.jets.pointVariables = V)
      (l : Location (onColumns G W A₀ e) false) (r : Location (onColumns G W A₀ e) true)
      (hl : ∀ j, l.point j ≠ 0) (hr : ∀ j, r.point j ≠ 0)
      (scales : l.inputScale = r.inputScale) (scale : l.inputScale = (onColumns G W A₀ e).scales c)
      (tl : l.theta = commonTime) (tr : r.theta = arcTime)
      (common : l.point = (onColumns G W A₀ e).jets.common) (point : HEq r.point sample)
      (norm : ‖u.val‖ = Real.exp (-((k : ℝ) ^ σ)))
      (eb : ∀ j, cb j = (chosenValues (A := onColumns G W A₀ e) B q m k l hl value u
        ((onColumns G W A₀ e).endpointSlot j)).val)
      (ea : ∀ j, ca j = (terminalValues true
            (sampledValues (A := onColumns G W A₀ e) B q m k r hr value u)
        ((onColumns G W A₀ e).endpointSlot j)).val)
      (clock : ‖arcTime‖ ≤ Real.exp ((k : ℝ) ^ σ) ∧ ‖arcTime⁻¹‖ ≤ Real.exp ((k : ℝ) ^ σ))
      (bound : ∀ j, ‖r.point j‖ ≤ Real.exp ((k : ℝ) ^ σ) ∧
        ‖(r.point j)⁻¹‖ ≤ Real.exp ((k : ℝ) ^ σ)) :
      InstalledOutputs V G W h d R B q m k σ value u c commonTime arcTime sample cb ca zb za
        (onColumns G W A₀ e) l r
        (torusAt (A := onColumns G W A₀ e) l tatePeriodUnit
           (chosenValues (A := onColumns G W A₀ e) B q m k l hl value u)
          ((onColumns G W A₀ e).chosenOutputLog
            (chosenValues (A := onColumns G W A₀ e) B q m k l hl value u) zb) (.inr 2) (.inr 5))
        (torusAt (A := onColumns G W A₀ e) r tatePeriodUnit
           (terminalValues true
            (sampledValues (A := onColumns G W A₀ e) B q m k r hr value u))
          ((onColumns G W A₀ e).chosenOutputLog
            (terminalValues true
            (sampledValues (A := onColumns G W A₀ e) B q m k r hr value u)) za) (.inr 2) (.inr 5))

set_option maxHeartbeats 400000 in
/-- A prescribed lift gives the paired test on its actual extensions. -/
theorem InstalledLift.tested {V G : FI} {J : Ranks.Hodge h d R}
    {B : Scales.Band} {q : Nat.Primes} {m : ℕ} {r : Pass D.1 H}
    {z : Fin h → C(H.Mark, ℂ)} {β θ : K₀} {hβ : β ≠ 0} {c : ℕ}
    {v : ℕ → L →+* ℂ} {i k : ℕ} {σ : ℝ} {pb pa : EmbeddingReturn D.1} {z₀ : Fin h → ℤ}
    {τ : K₀ →ₐ[ℚ] ℂ} {u : ℂˣ} {time : ℂ} {U : Type} {sample : U → ℂ} {cb ca : Fin h → ℂ}
    (g : a.InstalledLift V G J B q m r z β θ hβ c v i k σ pb pa z₀ τ u time sample cb ca) :
    a.TestedLift V G J B q m r z β θ hβ c v i k σ pb pa z₀
      (InstalledOutputs V G a.W h d R B q m k σ (Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ))
        u c (τ θ) time sample cb ca (fun j => z j (r.lift pb.y)) (fun j => z j (r.lift pa.y))) := by
  obtain ⟨S, A₀, e, fixed, place, ordinary, main, arc, hx, ha, scales, scale, ht, ht', common, point, norm,
    first, second, eb, ea, clock, bound⟩ := g
  let A := onColumns G a.W A₀ e
  let y' := terminalValues true (sampledValues (A := A) B q m k arc ha
    (Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)) u)
  exact ⟨S, A₀, e, fixed, place, ordinary, main, arc, hx, τ, u, y',
    A.chosenOutputLog y' (fun j => z j (r.lift pa.y)), scales, scale, ht, norm, first, second,
    .pair A₀ e fixed main arc hx ha scales scale ht ht' common point norm eb ea clock bound⟩

end DisplayColumns

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
