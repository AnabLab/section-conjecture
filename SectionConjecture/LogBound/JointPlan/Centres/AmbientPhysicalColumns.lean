import SectionConjecture.LogBound.JointPlan.Centres.AmbientColumnPrice
import SectionConjecture.LogBound.JointPlan.Centres.PhysicalScalarFrame

/-!
# Two comparisons on the actual nominated list

The moving inputs come from the controlled leg, with the same change
of paths at both ends. The scalar inputs describe the original nomination
and the values on the physical representative. The outputs use the
ordinary tapes of that nomination, without choosing new ideal flags.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open PadicSchanuel Encoding EncodingParameters
open MarkedWires Equations.Jet Filter Scales Coding FactorialColumns Restriction
open FlagInterpolation (push Tape)
open scoped Alphabet

variable (D : Band) (W I X O : FI) (h d R : ℕ)

local notation "Z₀" => Restriction.systems W h d R I X O
local notation "L" => LongScalar Z₀

set_option maxHeartbeats 400000 in
theorem eventually_raw_columns (C K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ k : ℝ in atTop, ∀ {H : Ranks.Hodge h d R}
      {A : HodgeData (Restriction.systems W h d R I X O).shape H} {arc : Bool} {p : Location A arc}
      (E E' : Extension p) (j : Fin R) (T : (L → ℂ) →ₗ[ℂ] (O.α → ℂ))
      {x δ : ℝ}, k ≤ x → δ ≤ C * Real.exp (-x) →
      (∀ l, ‖E.output l‖ ≤ k ^ 2) → (∀ l, ‖E'.output l - E.output l‖ ≤ Real.exp (-x)) →
      push (alignedScalarMatrix E E' j T) (centredScalarTape E j) =
        push (liftScalarMatrix T) (splitScalarFrame E').tape →
      (∀ l a, ‖alignedScalarMatrix E E' j T l a - (splitScalarFrame E).mat l a‖ ≤
        Real.exp (-x + 2 * k ^ (D.α + 10 * D.upper + D.τ₁))) →
      ∀ {m : Matrices W I X O h d R} (q : RawBlocks m) (U V : Tape ℂ W.α),
      MovingColumns q.activeMoving U δ K → MovingColumns q.dormantMoving V δ K →
      push (splitScalarFrame E).mat (centredScalarTape E j) = q.activeScalar →
      (splitScalarFrame E).tape = q.dormantScalar →
      PaidColumns (1 + 4 * (2 * R - 1)) k x m.first.tape
        (ambientTape Z₀ U (push (liftScalarMatrix T) (splitScalarFrame E').tape)) ∧
      PaidColumns (1 + 4 * (2 * R - 1)) k x m.second.tape
        (ambientTape Z₀ V (splitScalarFrame E').tape) := by
  filter_upwards [eventually_ge_atTop 1, eventually_pay_columns D h R (Fintype.card O.α) C K,
      eventually_split_error D h R (Fintype.card O.α)] with k hk pay err
  intro H A arc p E E' j T x δ hx hδ old diff actual active m q U V ma md first second
  have bound := splitScalarFrame_bounded E (sq_nonneg k) old
  constructor
  · obtain ⟨M, N, deg, read, rfl, bm, dm⟩ := ma
    exact pay hx hδ le_rfl (q.active_comparison E E' M N j T deg read first actual
      (Real.exp_pos _).le hK bm bound dm active)
  · obtain ⟨M, N, deg, read, rfl, bm, dm⟩ := md
    have hexp : Real.exp (-x) ≤ k ^ 2 :=
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (hk.trans hx)))).trans
        (one_le_pow₀ hk)
    have old' (u) : ‖E.output u‖ ≤ 2 * k ^ 2 := by linarith only [old u, sq_nonneg k]
    have changed (u) : ‖E'.output u‖ ≤ 2 * k ^ 2 := by
      rw [← sub_add_cancel (E'.output u) (E.output u), two_mul]
      exact (norm_add_le _ _).trans (add_le_add ((diff u).trans hexp) (old u))
    exact pay hx hδ (err x) (q.dormant_comparison E E' M N deg read second
      (splitScalarError_nonneg _ _ _ (by positivity) (Real.exp_pos _).le) hK bm bound dm
      (fun l a => (splitScalarFrame_entry_sub_le E' E (by positivity) (Real.exp_pos _).le
        changed old' diff l a).1))

set_option maxHeartbeats 400000 in
/-- The physical active tape here is the one evaluated by
`mem_physical_ambient`. The dormant tape has no scalar shear. -/
theorem eventually_physical_columns (C K : ℝ) (hK : 0 ≤ K) (N : ℕ)
    (hR : 0 < R) (τ : ℂˣ) {c : ℕ} (hc : 0 < c) :
    ∀ᶠ k : ℝ in atTop, ∀ {H : Ranks.Hodge h d R}
      {A : HodgeData (Restriction.systems W h d R I X O).shape H} {arc : Bool}
      (b : Location A arc) (y z : A.outputVariables.α → ℂˣ) (u f : A.outputVariables.α)
      {x δ : ℝ}, k ≤ x → δ ≤ C * Real.exp (-x) →
      Nat.card A.outputVariables.α = N → A.jets.EquationSize (k ^ (D.τ₁ / 2)) →
      y u = z u → y f = z f →
      y (A.outputCoordinates (.inr ())) = z (A.outputCoordinates (.inr ())) →
      ‖(z u).val‖ ≤ 1 → (z f).val = ((code D true R R k).H : ℂ) →
      pointValues A z = b.point →
      (∀ j, ‖b.point j‖ ≤ Real.exp (k ^ (D.α + 10 * D.upper))) →
      (∀ j, ‖pointValues A y j - b.point j‖ ≤ Real.exp (-x)) →
      b.inputScale = A.scales c →
      ∀ (i : Fin R) (Z Y : A.outputVariables.α → ℂ), (∀ j, ‖Z j‖ ≤ k ^ 2) →
      (∀ j, ‖Y j - Z j‖ ≤ Real.exp (-x)) →
      let E := torusAt b τ z Z u f
      let E' := torusAt b τ y Y u f
      let T := displacedScalarCorrection b i τ y Y u f
      ∀ {m : Matrices W I X O h d R} (q : RawBlocks m) (U V : Tape ℂ W.α),
      MovingColumns q.activeMoving U δ K → MovingColumns q.dormantMoving V δ K →
      push (splitScalarFrame E).mat (centredScalarTape E i) = q.activeScalar →
      (splitScalarFrame E).tape = q.dormantScalar →
      PaidColumns (1 + 4 * (2 * R - 1)) k x m.first.tape
        (ambientTape Z₀ U (push (liftScalarMatrix T) (splitScalarFrame E').tape)) ∧
      PaidColumns (1 + 4 * (2 * R - 1)) k x m.second.tape
        (ambientTape Z₀ V (splitScalarFrame E').tape) := by
  filter_upwards [eventually_ge_atTop 0, eventually_physical_frame D W I X O N h d R hR τ hc,
    eventually_raw_columns D W I X O h d R C K hK] with k hk scalar raw
  intro H A arc b y z u f x δ hx hδ card eqs hu hf ht hu' hf' hp hz hd scale i Z Y hZ delta
    E E' T m q U V ma md first second
  obtain ⟨actual, active⟩ :=
    scalar b y z u f card eqs (hk.trans hx) hu hf ht hu' hf' hp hz hd scale i Z Y hZ delta
  exact raw E E' i T hx hδ hZ delta actual active q U V ma md first second

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
