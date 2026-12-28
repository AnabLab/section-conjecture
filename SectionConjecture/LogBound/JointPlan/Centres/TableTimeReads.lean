import SectionConjecture.LogBound.JointPlan.Centres.TableJetReads
import SectionConjecture.LogBound.JointPlan.Centres.TimePlayback

/-!
# Scalar reads from two univariate coefficient estimates

Translate the full divided bracket with its external factor. The
sample time t need not coincide with the ground-field zero θ.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows PolyAction
open PadicSchanuel Encoding EncodingParameters Polylogarithm
open Scales PriceBounds Coding OutputJets Components Polynomials Brackets
open Equations.Jet MovingGates.Radial Arith
open scoped Alphabet

namespace FactorialColumns

variable {F : Type} [Field F] [NumberField F] (e : F →ₐ[ℚ] ℂ) (θ : F)

/-- Retain the external vanishing factor when translating the quotient. -/
def translatedQuotient (R : ℕ) (t : ℂ) (N : ℕ) (f : PowerSeries F) : Polynomial ℂ :=
  (Polynomial.X + Polynomial.C t - Polynomial.C (e θ)) ^ (2 * R - 1) *
    translatedBracket e t N f

/-- Reattach the factor using the original root and the sampled time. -/
theorem value_translatedQuotient (R : ℕ) {V : FI} (z : output V → ℂ) (n N : ℕ)
    (f : PowerSeries F) :
    (letter n z .t - algebraMap ℂ (Ambient.Space ℂ (output V) n) (e θ)) ^ (2 * R - 1) *
      value e z n (bracket V.α f N) =
        Polynomial.aeval (Ambient.delta ℂ (output V) n (.inr 0))
          (translatedQuotient e θ R (z (.inr 0)) N f) := by
  rw [value_translatedBracket, translatedQuotient, map_mul, map_pow, map_sub, map_add,
    Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C] <;> rfl

end FactorialColumns

namespace WireSide

open FactorialColumns (onColumns rampAt translatedBracket translatedQuotient
  value_translatedBracket value_translatedQuotient)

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

set_option maxHeartbeats 400000 in
/-- Two univariate coefficient estimates suffice for all ordinary reads. -/
theorem table_time_reads (last : j.val + 1 = R)
    (base : Base (multiplier P N₀ ^ m) (code B true R R k).H z₀)
    (hz : (y (.inl (.inr ()))).val = A.jets.embedding (α q.β))
    (he : (y (.inl (.inr ()))).val = e q.β)
    (hw : (y (.inr 4)).val = if side then 1 else 2)
    (ht : (y (.inr 0)).val = p.theta) (hs : p.inputScale = (A₀).scales a)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hr : JetBound C ramp₀)
    (cost : Fintype.card (Low (output V₀) n₀) * (C * ε) ≤ η)
    (neg : side = true → ∀ l i, i < n₀ →
      ‖(translatedBracket e p.theta N₀ (SmallColumns.arc (R := R) a x l)).coeff i -
         (p.inputTaylor j l).coeff i‖ ≤ ε)
    (eqn : side = true → ∀ l i, i < n₀ →
      ‖PowerSeries.coeff i (p.timeTrace ((A₀).jets.equationColumn l)) -
        (translatedQuotient e θ R p.theta N₀ (U.quotient l)).coeff i‖ ≤ ε) :
    (∀ o l, ReadsJet (V := V₀) j.val R K₀ (q.a * b.a) y η (U.physical.step side o (.inl l))
      (scalarGerm p j y Y (.inr 2) (.inr 5) o l)) ∧
    (∀ o μ, ReadsJet (V := V₀) j.val R K₀ (q.a * b.a) y η (U.physical.w o μ)
      (copyGerm p j y Y (.inr 2) (.inr 5) o μ)) := by
  have hη : 0 ≤ η := (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC hε)).trans cost
  refine table_jet_reads U p j y Y e last hη base hz he hw ht hs ?_ ?_
  · intro hside l
    rw [← mul_sub, value_translatedBracket, ht]
    unfold tableInclusion
    rw [p.negative_polynomial j hside l]
    exact (A₀).ramp_time_dist j hC hε hr cost _ _ (neg hside l)
  · intro hside l
    rw [value_translatedQuotient, ht]
    unfold tableInclusion
    rw [p.timeCorrection_polynomial j]
    refine (A₀).ramp_time_dist j hC hε hr cost _ _ ?_
    intro i hi
    rw [Location.timeTaylor, PowerSeries.coeff_trunc, ite_eq_left hi]
    exact eqn hside l i hi

end WireSide
end SectionConjecture.LogBound.JointPlan.Centres
