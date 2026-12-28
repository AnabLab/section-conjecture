import SectionConjecture.LogBound.JointPlan.Centres.ArcCodeErrors

/-!
# Actual finite table at the analytic sample

One chart supplies all the global and local coordinate series. The
stored quotient identity supplies the second correction. All analytic
and radius hypotheses are needed only at the arc shutter.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows PolyAction
open PadicSchanuel Encoding EncodingParameters Polylogarithm
open Scales PriceBounds Coding OutputJets Components Polynomials Brackets
open Equations.Jet MovingGates.Radial Arith
open scoped Alphabet

namespace WireSide

open OAI.NumberTheory.RankCircuits.EC
open FactorialColumns (onColumns rampAt input_code_le equation_code_le)
local notation "w∞" => World.inf (RingEquiv.refl ℂ)

variable {h d R : ℕ} {H : Ranks.Hodge h d R} {S : MarkedWires.Shape} {T W : FI}
  {A : HodgeData S H} {ι : A.jets.equationGenerators.α ↪ T.α}
  {F : Type} [Field F] [NumberField F] {θ : F} {P : Nat.Primes}
  {α : F →+* A.jets.field} {q : Coding.OutputJets.Pair A.jets.pointVariables P θ R}
  {b : Polynomials A.jets.pointVariables q.β R} {hR : 1 < R} {anchor : Fin h}
  {a : ℕ} {B : Band} {m : ℕ} {c k : ℝ} {x : A.jets.pointVariables.α → PowerSeries F}
  (U : SmallColumns.Table α q b T W d hR (fun i => A.jets.torusAndLie (.inl i))
    (fun i => A.jets.torusAndLie (.inr i)) anchor a B m c k
    (onColumns T W A ι).jets.ordinaryEquationColumn x)
  {side : Bool} (p : Location (onColumns T W A ι) side) (j : Fin R)
  (y : output A.jets.pointVariables → ℂˣ) (Y : output A.jets.pointVariables → ℂ)
  (e : F →ₐ[ℚ] ℂ) {η C ε : ℝ}

local notation "V₀" => JetData.pointVariables (HodgeData.jets A)
local notation "A₀" => onColumns T W A ι
local notation "z₀" => (fun i => Units.val (y i))
local notation "n₀" => (Fin.val j + 1)
local notation "ramp₀" => Units.val (rampAt y (Sum.inr 2) (Sum.inr 5) R (Fin.val j + 1))
local notation "K₀" => EncodingParameters.K (code B true R R k)
local notation "N₀" => ⌊ramp B k⌋₊

variable {r v ρ M : ℝ} {u : A.jets.pointVariables.α → (Unit → ℂ) → ℂ}
local notation "s₀" => ((1 / 2 : ℝ) * (v * r))

set_option maxHeartbeats 400000 in
/-- Use one chart for all scalar and copy addresses of the physical tape.
At the common shutter the bounds on the two tails are vacuous. -/
theorem table_analytic_reads (last : j.val + 1 = R)
    (base : Base (multiplier P N₀ ^ m) (code B true R R k).H z₀)
    (hz : (y (.inl (.inr ()))).val = A.jets.embedding (α q.β))
    (he : e.toRingHom = A.jets.embedding.comp α)
    (hw : (y (.inr 4)).val = if side then 1 else 2)
    (ht : (y (.inr 0)).val = p.theta) (hs : p.inputScale = (A₀).scales a)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hr : JetBound C ramp₀)
    (cost : Fintype.card (Low (output V₀) n₀) * (C * ε) ≤ η)
    (shrink : side = true → 0 < v ∧ v < 1 ∧ 0 < ρ ∧ ‖p.theta‖ + ρ ≤ s₀)
    (glob : side = true → ∀ i, w∞.HasSeries (fun _ : Unit => s₀) (u i)
      (PowerSeries.map e.toRingHom (x i)))
    (loc : side = true → ∀ i, w∞.HasSeriesAt (u i) (fun _ => p.theta)
      (A.jets.displacement i + algebraMap ℂ (PowerSeries ℂ) (p.point i)))
    (first : side = true → ∀ l, w∞.CoeffBound (fun _ : Unit => r)
      (PowerSeries.map e.toRingHom (SmallColumns.arc (R := R) a x l)) M)
    (second : side = true → ∀ l, w∞.CoeffBound (fun _ : Unit => r)
      (PowerSeries.map e.toRingHom (U.quotient l)) M)
    (rate : side = true → ∀ i, i < n₀ →
      M * v ^ (N₀ + 1) * 2 ≤ ε * ρ ^ i ∧
      (s₀ + ‖e θ‖) ^ (2 * R - 1) * (M * v ^ (N₀ + 1) * 2) ≤ ε * ρ ^ i) :
    (∀ o l, ReadsJet (V := V₀) j.val R K₀ (q.a * b.a) y η (U.physical.step side o (.inl l))
      (scalarGerm p j y Y (.inr 2) (.inr 5) o l)) ∧
    (∀ o μ, ReadsJet (V := V₀) j.val R K₀ (q.a * b.a) y η (U.physical.w o μ)
      (copyGerm p j y Y (.inr 2) (.inr 5) o μ)) := by
  have basis : (y (.inl (.inr ()))).val = e q.β :=
    hz.trans (DFunLike.congr_fun he q.β).symm
  refine table_time_reads U p j y Y e last base hz basis hw ht hs hC hε hr cost ?_ ?_
  · intro arc l i hi
    obtain ⟨hv, hv', hρ, ht'⟩ := shrink arc
    exact input_code_le e p j N₀ a l hs (glob arc) (loc arc) (first arc l)
      hv hv' hρ ht' i hi (rate arc i hi).1
  · intro arc l i hi
    obtain ⟨hv, hv', hρ, ht'⟩ := shrink arc
    have image : MvPolynomial.map e.toRingHom (U.equation l) = (A₀).jets.equationColumn l := by
      rw [he, ← MvPolynomial.map_map, U.descends]
      exact (A₀).jets.equationColumn_map l
    exact equation_code_le e p N₀ θ (U.quotient l) (U.equation l) ((A₀).jets.equationColumn l)
      image (U.divides l) (glob arc) (loc arc) (second arc l) hv hv' hρ ht' i (rate arc i hi).2

end WireSide
end SectionConjecture.LogBound.JointPlan.Centres
