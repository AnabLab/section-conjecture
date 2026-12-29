import SectionConjecture.LogBound.JointPlan.Centres.SharedScalarColumns
import SectionConjecture.LogBound.JointPlan.Centres.PhysicalScalarFrame

/-!
# The two ordinary comparisons on both scalar lists

The displacement is priced before transfer and before the two scalar
probes are stitched. The short tape retains the shared constant,
positive and negative inputs and output.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open PadicSchanuel Encoding EncodingParameters
open MarkedWires Equations.Jet Filter Scales Coding FactorialColumns
open FlagInterpolation (push pull Tape std)
open scoped Alphabet

/-- Simultaneous price bounds on the full list and on its restriction to the shared slots. -/
def PaidScalarLists {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (n : ℕ) (k x : ℝ) (F G : Tape ℂ (I ⊕ J)) : Prop :=
  PaidColumns n k x F G ∧
    PaidColumns n k x (pull (Groups.matInr I J ℂ) F) (pull (Groups.matInr I J ℂ) G)

theorem eventually_pay_scalar_lists (D : Band) (h R N : ℕ) :
    ∀ᶠ k : ℝ in atTop, ∀ {x ε : ℝ}, k ≤ x →
      ε ≤ Real.exp (-x + 2 * k ^ (D.α + 10 * D.upper + D.τ₁)) →
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        {B A : Matrix (I ⊕ J) (I ⊕ J) ℂ} {S F G : Tape ℂ (I ⊕ J)},
      KeepsShared B → KeepsShared A →
      ColumnComparison B A S F G ε (splitScalarPrice h R N (k ^ 2)) →
      PaidScalarLists (1 + 4 * (2 * R - 1)) k x F G := by
  filter_upwards [eventually_pay_columns D h R N 0 0] with k pay
  intro x ε hx hε I J _ _ _ _ B A S F G b a q
  have larger : ColumnComparison B A S F G (max 0 ε)
      (max 0 (splitScalarPrice h R N (k ^ 2))) :=
    ⟨q.unit, q.first, q.second, fun i j => (q.diff i j).trans (le_max_right _ _),
      fun i j => (q.inv i j).trans (le_max_right _ _)⟩
  have hz : (0 : ℝ) ≤ 0 * Real.exp (-x) := by simp
  exact ⟨pay hx hz hε larger, pay hx hz hε (larger.shared b a)⟩

set_option maxHeartbeats 400000 in
theorem eventually_scalar_lists (D : Band) (W I X O : FI) (N h d R : ℕ)
    (hR : 0 < R) (τ : ℂˣ) {c : ℕ} (hc : 0 < c) :
    ∀ᶠ k : ℝ in atTop, ∀ {H : Ranks.Hodge h d R}
      {A : HodgeData (Restriction.systems W h d R I X O).shape H} {arc : Bool}
      (b : Location A arc) (y z : A.outputVariables.α → ℂˣ) (u f : A.outputVariables.α) {x : ℝ},
      Nat.card A.outputVariables.α = N → A.jets.EquationSize (k ^ (D.τ₁ / 2)) →
      k ≤ x → y u = z u → y f = z f →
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
      let C := displacedScalarCorrection b i τ y Y u f
      ∀ {m : Matrices W I X O h d R} (q : RawBlocks m),
      push (splitScalarFrame E).mat (centredScalarTape E i) = q.activeScalar →
      (splitScalarFrame E).tape = q.dormantScalar →
      PaidScalarLists (1 + 4 * (2 * R - 1)) k x q.activeScalar
        (push (liftScalarMatrix C) (splitScalarFrame E').tape) ∧
      PaidScalarLists (1 + 4 * (2 * R - 1)) k x q.dormantScalar (splitScalarFrame E').tape := by
  filter_upwards [eventually_ge_atTop 1, eventually_physical_frame D W I X O N h d R hR τ hc,
    eventually_pay_scalar_lists D h R (Fintype.card O.α),
    eventually_split_error D h R (Fintype.card O.α)] with k hk frame pay err
  intro H A arc b y z u f x card eqs hx hu hf ht hu' hf' hp hz hd scale i Z Y hZ delta
    E E' C m q first second
  have hx₀ := zero_le_one.trans (hk.trans hx)
  obtain ⟨actual, diff⟩ :=
    frame b y z u f card eqs hx₀ hu hf ht hu' hf' hp hz hd scale i Z Y hZ delta
  have bound := splitScalarFrame_bounded E (sq_nonneg k) hZ
  constructor
  · exact pay hx le_rfl (keepsShared_split E) (keepsShared_aligned E E' i C)
      (S := centredScalarTape E i)
      ⟨(splitScalarFrame E).unit, first, actual, diff, fun l a => (bound l a).2⟩
  · have small : Real.exp (-x) ≤ k ^ 2 :=
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx₀)).trans (one_le_pow₀ hk)
    have old (l) : ‖E.output l‖ ≤ 2 * k ^ 2 := by
      change ‖Z l‖ ≤ _
      linarith only [hZ l, sq_nonneg k]
    have changed (l) : ‖E'.output l‖ ≤ 2 * k ^ 2 := by
      change ‖Y l‖ ≤ _
      rw [← sub_add_cancel (Y l) (Z l), two_mul]
      exact (norm_add_le _ _).trans (add_le_add ((delta l).trans small) (hZ l))
    exact pay hx (err x) (keepsShared_split E) (keepsShared_split E')
      (S := std (splitScalarDegree A))
      ⟨(splitScalarFrame E).unit, second, rfl,
        fun l a => (splitScalarFrame_entry_sub_le E' E (by positivity) (Real.exp_pos _).le
          changed old delta l a).1, fun l a => (bound l a).2⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
