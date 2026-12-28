import SectionConjecture.LogBound.JointPlan.Centres.AnalyticTableReads
import SectionConjecture.LogBound.JointPlan.Centres.UniformColumnLimit
import SectionConjecture.LogBound.JointPlan.Centres.PlaybackLogChange
import SectionConjecture.LogBound.CorrectionSlots.PlaybackPrices

/-!
# Matrix accuracy at a physical terminal point

The analytic inputs are conditional on the arc shutter. Both shutters
use the same scale, matrix exponent and truncation order. The analytic
error and the cutoff error have already been paid before the last
application of the packed matrix estimate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows PolyAction
open PadicSchanuel Encoding EncodingParameters Polylogarithm
open Scales PriceBounds Coding OutputJets Components Polynomials Brackets
open Equations.Jet MovingGates.Radial Arith
open TorusExpansion
open scoped Alphabet MvPolynomialNorm

namespace WireSide

open OAI.NumberTheory.RankCircuits.EC
open FactorialColumns (onColumns PhysicalJetBounds)
local notation "w∞" => World.inf (RingEquiv.refl ℂ)

variable {h d R : ℕ} {H : Ranks.Hodge h d R} {S : MarkedWires.Shape} {T W : FI}
  {A : HodgeData S H} {ι : A.jets.equationGenerators.α ↪ T.α}
  {F : Type} [Field F] [NumberField F] {θ : F} {P : Nat.Primes}
  {α : F →+* A.jets.field} {q : Coding.OutputJets.Pair A.jets.pointVariables P θ R}
  {b : Polynomials A.jets.pointVariables q.β R} {hR : 1 < R} {anchor : Fin h}
  {a : ℕ} {B : Band} {m : ℕ} {c : ℝ} {k : ℕ} {x : A.jets.pointVariables.α → PowerSeries F}
  (U : SmallColumns.Table α q b T W d hR (fun i => A.jets.torusAndLie (.inl i))
    (fun i => A.jets.torusAndLie (.inr i)) anchor a B m c k
    (onColumns T W A ι).jets.ordinaryEquationColumn x)
  {side : Bool} (p : Location (onColumns T W A ι) side) (j : Fin R)
  (y : output A.jets.pointVariables → ℂˣ) (Y : output A.jets.pointVariables → ℂ)
  (e : F →ₐ[ℚ] ℂ) {ε s : ℝ} {N : ℕ}

local notation "V₀" => JetData.pointVariables (HodgeData.jets A)
local notation "A₀" => onColumns T W A ι
local notation "z₀" => (fun i => Units.val (y i))
local notation "n₀" => (Fin.val j + 1)
local notation "F₀" => PolynomialCopies.model (scalarShape (onColumns T W A ι) hR anchor) hR anchor (Request h d)
local notation "N₀" => ⌊ramp B k⌋₊

variable {r v ρ M : ℝ} {u : A.jets.pointVariables.α → (Unit → ℂ) → ℂ}
local notation "s₀" => ((1 / 2 : ℝ) * (v * r))

set_option maxHeartbeats 400000 in
/-- Compare all entries of the actual table with the scaled Taylor
matrix using an allowance chosen uniformly for all selectors. -/
theorem priced_table_matrix (last : j.val + 1 = R)
    (limit : ∀ (sel : Fin h → (V₀).α) (i : Fin h),
      ColumnLimit (FactorialColumns.parameters V₀ T W hR sel i) (Request h d) N)
    (price : SmallColumns.PlaybackPrices U side z₀ s N ε)
    (bounds : PhysicalJetBounds R k y Y)
    (base : Base (multiplier P N₀ ^ m) (code B true R R k).H z₀)
    (hz : (y (.inl (.inr ()))).val = A.jets.embedding (α q.β))
    (he : e.toRingHom = A.jets.embedding.comp α)
    (hw : (y (.inr 4)).val = if side then 1 else 2)
    (ht : (y (.inr 0)).val = p.theta) (hs : p.inputScale = (A₀).scales a)
    (shrink : side = true → 0 < v ∧ v < 1 ∧ 0 < ρ ∧ ‖p.theta‖ + ρ ≤ s₀)
    (glob : side = true → ∀ i, w∞.HasSeries (fun _ : Unit => s₀) (u i)
      (PowerSeries.map e.toRingHom (x i)))
    (loc : side = true → ∀ i, w∞.HasSeriesAt (u i) (fun _ => p.theta)
      (A.jets.displacement i + algebraMap ℂ (PowerSeries ℂ) (p.point i)))
    (first : side = true → ∀ l, w∞.CoeffBound (fun _ : Unit => r)
      (PowerSeries.map e.toRingHom (SmallColumns.arc (R := R) a x l)) M)
    (second : side = true → ∀ l, w∞.CoeffBound (fun _ : Unit => r)
      (PowerSeries.map e.toRingHom (U.quotient l)) M)
    (rate : side = true → ∀ i, i < R →
      M * v ^ (N₀ + 1) * 2 ≤ playbackError B k * ρ ^ i ∧
      (s₀ + ‖e θ‖) ^ (2 * R - 1) * (M * v ^ (N₀ + 1) * 2) ≤ playbackError B k * ρ ^ i) :
    (∀ o i l, dist (((F₀).lifts (U.physical.step side) Y o i).coeff l)
      (((playbackScale R (q.a * b.a) •
        taylorLifts p j tatePeriodUnit y Y (.inr 2) (.inr 5) hR anchor) o i).coeff l) ≤
      columnError B k) ∧
    ∀ l i, dist (wireMatrix ((F₀).flag (U.physical.step side) Y) l i)
      (wireMatrix ((F₀).model Y (playbackScale R (q.a * b.a) •
        taylorLifts p j tatePeriodUnit y Y (.inr 2) (.inr 5) hR anchor)) l i) ≤
          Real.exp (-((k : ℝ) ^ (1 + ε))) := by
  obtain ⟨D, hD, half, degree, decay, cost, ordinary, matrix⟩ := price
  have sum : Fintype.card (Low (output V₀) n₀) * (Real.exp k * playbackError B k) ≤
      ordinaryError B k := by
    rw [last]
    exact ordinary
  have err : 0 ≤ playbackError B k := (Real.exp_pos _).le
  obtain ⟨scalar, copies⟩ := table_analytic_reads U p j y Y e last base hz he hw ht hs
    (Real.exp_pos _).le err (bounds.ramp j) sum shrink glob loc first second
    (fun arc i hi => rate arc i (hi.trans_eq last))
  have compare := table_taylor_dist_of_limit T W A ι hR anchor
    (limit (fun i => A.jets.torusAndLie (.inl i)) anchor)
  have estimate := compare U.physical side p j last (code B true R R k).K (q.a * b.a)
    y Y bounds.spin_eq bounds.two bounds.log_norm (Real.exp_pos _).le
    (ordinaryError_nonneg B k) (Nat.cast_nonneg k) hD (columnError_nonneg B k)
    half (bounds.change j) degree decay cost scalar copies
  exact ⟨estimate.1, fun l i => (estimate.2 l i).trans matrix⟩

end WireSide
end SectionConjecture.LogBound.JointPlan.Centres
