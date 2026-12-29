import SectionConjecture.LogBound.JointPlan.Centres.PlaybackAddresses
import SectionConjecture.LogBound.JointPlan.Centres.PhysicalInputJets

/-!
# From the physical table to the two Taylor read hypotheses

The shared point terms cancel before any estimate. At the common
shutter both ordinary errors are zero. At the arc shutter only the
two univariate truncations remain, at their prescribed time.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows PolyAction
open PadicSchanuel Encoding EncodingParameters Polylogarithm
open Scales PriceBounds Coding OutputJets Components Polynomials Brackets
open Equations.Jet MovingGates.Radial Arith
open FactorialColumns (onColumns pointValues rampAt onSlots_input onSlots_copy
  onSlots_equation onSlots_constant)
open scoped Alphabet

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
  (e : F →ₐ[ℚ] ℂ) {η : ℝ}

local notation "V₀" => JetData.pointVariables (HodgeData.jets A)
local notation "A₀" => onColumns T W A ι
local notation "z₀" => (fun i => Units.val (y i))
local notation "n₀" => (Fin.val j + 1)
local notation "ramp₀" => Units.val (rampAt y (Sum.inr 2) (Sum.inr 5) R (Fin.val j + 1))
local notation "J₀" => Ambient.Space ℂ (output V₀) n₀
local notation "incl₀" => tableInclusion A T W ι j
local notation "K₀" => EncodingParameters.K (code B true R R k)

set_option maxHeartbeats 400000 in
/-- At the final jet, only the two arc corrections require approximation bounds. -/
theorem table_jet_reads (last : j.val + 1 = R) (hη : 0 ≤ η)
    (base : Base (multiplier P ⌊ramp B k⌋₊ ^ m) (code B true R R k).H z₀)
    (hz : (y (.inl (.inr ()))).val = A.jets.embedding (α q.β))
    (he : (y (.inl (.inr ()))).val = e q.β)
    (hw : (y (.inr 4)).val = if side then 1 else 2)
    (ht : (y (.inr 0)).val = p.theta) (hs : p.inputScale = (A₀).scales a)
    (neg : side = true → ∀ l, JetBound η
      (ramp₀ * value e z₀ n₀ (bracket (V₀).α (SmallColumns.arc (R := R) a x l) ⌊ramp B k⌋₊) -
       ramp₀ * incl₀ (p.negative j l)))
    (eqn : side = true → ∀ l, JetBound η (ramp₀ *
      (incl₀ (((A₀).jets.arc j).timeCorrection
         (JetArc.polynomialColumn p.point ((A₀).jets.equationColumn l))) -
       (letter n₀ z₀ .t - algebraMap ℂ J₀ (e θ)) ^ (2 * R - 1) *
         value e z₀ n₀ (bracket (V₀).α (U.quotient l) ⌊ramp B k⌋₊)))) :
    (∀ o l, ReadsJet (V := V₀) j.val R K₀ (q.a * b.a) y η (U.physical.step side o (.inl l))
      (scalarGerm p j y Y (.inr 2) (.inr 5) o l)) ∧
    (∀ o μ, ReadsJet (V := V₀) j.val R K₀ (q.a * b.a) y η (U.physical.w o μ)
      (copyGerm p j y Y (.inr 2) (.inr 5) o μ)) := by
  have zero : incl₀ 0 = 0 := map_zero ((A₀).includeJetL j)
  have sub (u v : Ambient.Joint (V₀).α j.val) :
      incl₀ (u - v) = incl₀ u - incl₀ v := (A₀).includeJet_sub j u v
  have diff (u : J₀) : JetBound η (u - u) := by
    refine (jetBound_iff _).mpr fun i => ?_
    simp [hη]
  refine playback_addresses p j y Y hR anchor U.physical side hη ?_ ?_ ?_ ?_ ?_
  · intro l
    let D := incl₀
      (JetArc.polynomialColumn (pointValues A₀ y) ((A₀).jets.equationColumn l))
    let f := (letter n₀ z₀ .t - algebraMap ℂ J₀ (e θ)) ^ (2 * R - 1) *
      value e z₀ n₀ (bracket (V₀).α (U.quotient l) ⌊ramp B k⌋₊)
    have raw := U.slot_equation base last.le A.jets.embedding hz e he side hw l
    refine ⟨ramp₀ * (D - if side then f else 0), raw.trans ?_, ?_⟩
    · exact congrArg (fun t : J₀ => (q.a * b.a : ℕ) * (ramp₀ * (t - if side then f else 0)))
        (onSlots_equation A j T W ι y l)
    · erw [Location.displacedEquation, sub]
      by_cases hside : side = true
      · have cancel (r u v w : J₀) (hb : JetBound η (r * (w - v))) :
            JetBound η (r * (u - v) - r * (u - w)) := by
          rw [← mul_sub, show u - v - (u - w) = w - v by abel]
          exact hb
        simp only [ite_eq_left hside]
        exact cancel ramp₀ D f
          (incl₀ (((A₀).jets.arc j).timeCorrection
            (JetArc.polynomialColumn p.point ((A₀).jets.equationColumn l)))) (eqn hside l)
      · simp only [ite_eq_right hside]
        erw [zero]
        exact diff _
  · apply ReadsJet.exact_read hη
    exact (U.slot_shared base last.le A.jets.embedding hz (.inr (.inr none))).trans
      (congrArg (fun t : J₀ => (q.a * b.a : ℕ) * (ramp₀ * t))
        (onSlots_constant A j A.jets.embedding T W ι y))
  · intro l
    apply ReadsJet.exact_read hη
    exact (U.slot_shared base last.le A.jets.embedding hz (.inr (.inr (some l)))).trans
      (congrArg (fun t : J₀ => (q.a * b.a : ℕ) * (ramp₀ * t))
        (onSlots_input A.jets.embedding p j y last ht a hs l))
  · intro l
    refine ⟨_, U.slot_negative base last.le e he side hw l, ?_⟩
    by_cases hside : side = true
    · rw [ite_eq_left hside]
      exact neg hside l
    · simp only [Location.negative, ite_eq_right hside]
      erw [zero, mul_zero]
      exact diff _
  · intro μ
    apply ReadsJet.exact_read hη
    exact (U.slot_shared base last.le A.jets.embedding hz (.inr (.inl μ))).trans
      (congrArg (fun t : J₀ => (q.a * b.a : ℕ) * t)
        (onSlots_copy A.jets.embedding p j y Y μ))

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
