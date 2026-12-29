import SectionConjecture.LogBound.SeedEstimates.InstalledAt
import SectionConjecture.LogBound.SeedEstimates.InstalledOutputs

/-!
# Keeping the original row through nomination

A test may constrain the Hodge data and its generator embedding before
padding. The same two locations and logarithms also give the ordinary
installed output test when this condition is forgotten.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Transport Function JointPlan.Centres JointPlan.Centres.WireSide
open JointPlan.Centres.Restriction MarkedWires Equations.Jet MeasuredFlags Filter
open FactorialColumns (onColumns torusAt chosenValues)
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

/-- The installed pair together with a condition on the unpadded Hodge row. -/
inductive RowOutputs (V G W : FI) (h d R : ℕ)
    (keep : ∀ {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A₀ : HodgeData S J),
      (A₀.jets.equationGenerators.α ↪ G.α) → Prop)
    (B : Scales.Band) (q : Nat.Primes)
    (m k : ℕ) (σ : ℝ) (value u : ℂˣ) (c : ℕ) (commonTime arcTime : ℂ)
    {U : Type} (sample : U → ℂ) (cb ca zb za : Fin h → ℂ) :
    ∀ {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A : HodgeData S J)
      (l : Location A false) (r : Location A true), Extension l → Extension r → Prop where
  | pair {S : MarkedWires.Shape} {J : Ranks.Hodge h d R}
      (A₀ : HodgeData S J) (e : A₀.jets.equationGenerators.α ↪ G.α)
      (fixed : A₀.jets.pointVariables = V) (kept : keep A₀ e)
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
      RowOutputs V G W h d R keep B q m k σ value u c commonTime arcTime sample cb ca zb za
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
/-- Forget the extra condition without changing either nominated extension. -/
theorem RowOutputs.installed {V G W : FI}
    {keep : ∀ {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A₀ : HodgeData S J),
      (A₀.jets.equationGenerators.α ↪ G.α) → Prop}
    {B : Scales.Band} {q : Nat.Primes} {m k : ℕ} {σ : ℝ} {value u : ℂˣ} {c : ℕ}
    {commonTime arcTime : ℂ} {U : Type} {sample : U → ℂ} {cb ca zb za : Fin h → ℂ}
    {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} {A : HodgeData S J}
    {l : Location A false} {r : Location A true} {X : Extension l} {Y : Extension r}
    (g : RowOutputs V G W h d R keep B q m k σ value u c commonTime arcTime
      sample cb ca zb za A l r X Y) :
    InstalledOutputs V G W h d R B q m k σ value u c commonTime arcTime
      sample cb ca zb za A l r X Y := by
  match g with
  | .pair A₀ e fixed _ main arc hx ha scales scale ht ht' common point norm eb ea clock bound =>
    exact .pair A₀ e fixed main arc hx ha scales scale ht ht' common point norm eb ea clock bound

set_option maxHeartbeats 400000 in
/-- Nominate the installed locations with the condition on their original row. -/
theorem InstalledAt.row_tested {V G : FI} {S : MarkedWires.Shape} {J : Ranks.Hodge h d R}
    {A₀ : HodgeData S J} {e : A₀.jets.equationGenerators.α ↪ G.α}
    (keep : ∀ {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A₀ : HodgeData S J),
      (A₀.jets.equationGenerators.α ↪ G.α) → Prop)
    (fixed : A₀.jets.pointVariables = V) (kept : keep A₀ e)
    {B : Scales.Band} {q : Nat.Primes} {m : ℕ} {r : Pass D.1 H}
    {z : Fin h → C(H.Mark, ℂ)} {β θ : K₀} {hβ : β ≠ 0} {c : ℕ}
    {v : ℕ → L →+* ℂ} {i k : ℕ} {σ : ℝ} {pb pa : EmbeddingReturn D.1} {z₀ : Fin h → ℤ}
    {τ : K₀ →ₐ[ℚ] ℂ} {u : ℂˣ} {time : ℂ} {U : Type} {sample : U → ℂ} {cb ca : Fin h → ℂ}
    (g : a.InstalledAt (G := G) A₀ e B q m r z β θ hβ c v i k σ pb pa z₀ τ u time sample cb ca) :
    a.TestedLift V G J B q m r z β θ hβ c v i k σ pb pa z₀
      (RowOutputs V G a.W h d R keep B q m k σ (Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ))
        u c (τ θ) time sample cb ca (fun j => z j (r.lift pb.y)) (fun j => z j (r.lift pa.y))) := by
  obtain ⟨place, ordinary, main, arc, hx, ha, scales, scale, ht, ht', common, point, norm,
    first, second, eb, ea, clock, bound⟩ := g
  let A := onColumns G a.W A₀ e
  let y' := terminalValues true (sampledValues (A := A) B q m k arc ha
    (Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)) u)
  exact ⟨S, A₀, e, fixed, place, ordinary, main, arc, hx, τ, u, y',
    A.chosenOutputLog y' (fun j => z j (r.lift pa.y)), scales, scale, ht, norm, first, second,
    .pair A₀ e fixed kept main arc hx ha scales scale ht ht' common point norm eb ea clock bound⟩

end DisplayColumns

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
