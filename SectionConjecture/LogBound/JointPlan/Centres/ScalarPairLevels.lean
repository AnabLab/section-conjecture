import SectionConjecture.LogBound.JointPlan.Centres.ScalarPacking

/-!
# Two scalar lists from the inverse of one pinned matrix

Read each output on its own list. The second output is evaluated with
zero equation and duplicate inputs, even though those entries are free
on the first list. This criterion is on all levels of both filtrations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows PolyAction
open PadicSchanuel.Polylogarithm MvPolynomial Matrix Restriction PolynomialCopies
open FlagInterpolation (Tape push pull)
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData (systems W h d R I X O).shape H} {arc : Bool} {p : Location A arc}
    (E : Extension p) (hR : 1 < R) (a : Fin h)

local notation "S₀" => scalarShape A hR a
local notation "Z₀" => systems W h d R I X O
local notation "L" => LongScalar Z₀

def shortVector (t : ℂ) (x n : X.α → ℂ) (o : O.α → ℂ) :
    Unit ⊕ X.α ⊕ X.α ⊕ O.α → ℂ :=
  Sum.elim (fun _ => t) (Sum.elim x (Sum.elim n o))

/-- Test the two lists of the scalar probe on the original common
filtration. The short register is its pullback to the shared inputs. -/
def scalarPairAt (F : Tape ℂ L) (k : ℤ) (D : Coeff h d R → ℂ) (i : I.α → ℂ)
    (t : Bool → ℂ) (x n : Bool → X.α → ℂ) (o : Bool → O.α → ℂ) : Prop :=
  scalarVector (W := W) D i (t false) (x false) (n false) (o false) ∈ F k ∧
    shortVector (t true) (x true) (n true) (o true) ∈
      pull (Groups.matInr ((Z₀).duplicate.α ⊕ I.α) (Z₀).shape.shared.α ℂ) F k

/-- Centred correction on the two lists before carrying the output
translation back to the uncentred coordinates. -/
def pairCorrection (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)) (D : Coeff h d R → ℂ)
    (i : I.α → ℂ) (t : Bool → ℂ) (x n : Bool → X.α → ℂ) (b : Bool) : O.α → ℂ :=
  centredScalarCorrection E C
    (scalarVector (W := W) (if b then 0 else D) (if b then 0 else i) (t b) (x b) (n b) 0)

variable (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : Bool → ℂ)
    (x n : Bool → X.α → ℂ) (o : Bool → O.α → ℂ)

private theorem mem_short_pull {U V : Type} [Fintype V] [DecidableEq V]
    (F : Tape ℂ (U ⊕ V)) (k : ℤ) (v : V → ℂ) :
    v ∈ pull (Groups.matInr U V ℂ) F k ↔ Sum.elim (0 : U → ℂ) v ∈ F k := by
  change Groups.matInr U V ℂ *ᵥ v ∈ F k ↔ _
  rw [Groups.matInr_mulVec]

set_option maxHeartbeats 400000 in
theorem scalarPairAt_mem (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)) (kill : ∀ u, C (scalarPure u) = 0)
    (k : ℤ) :
    scalarPairAt (push (liftScalarMatrix C) (splitScalarFrame E).tape) k D i t x n o ↔
      E.copyStep k D ∧ ((R : ℤ) < k → i = 0 ∧ ∀ b, t b = 0 ∧ x b = 0 ∧ n b = 0) ∧
      ∀ b l, ((A.outputColumns l).val.degree : ℤ) < k →
        centredOut A E.output (o b) l +
          pairCorrection E C (centredCoeff E.endpoint D) i t x n b l = 0 := by
  unfold scalarPairAt
  rw [mem_short_pull]
  have eq : Sum.elim (0 : (Z₀).duplicate.α ⊕ I.α → ℂ)
      (shortVector (t true) (x true) (n true) (o true)) =
      scalarVector (W := W) 0 0 (t true) (x true) (n true) (o true) := by
    funext j
    rcases j with ((j | j) | j) <;> rfl
  rw [eq, scalarModel_mem E C _ _ _ _ _ _ kill, scalarModel_mem E C _ _ _ _ _ _ kill, map_zero]
  constructor
  · rintro ⟨⟨copy, left, ao⟩, ⟨_, right, bo⟩⟩
    refine ⟨copy, fun hk => ⟨(left hk).1, ?_⟩, ?_⟩
    · intro b
      cases b
      · exact (left hk).2
      · exact (right hk).2
    · intro b
      cases b
      · exact ao
      · exact bo
  · rintro ⟨copy, inputs, out⟩
    exact ⟨⟨copy, fun hk => ⟨(inputs hk).1, (inputs hk).2 false⟩, out false⟩,
      ⟨E.copyStep_zero k, fun hk => ⟨rfl, (inputs hk).2 true⟩, out true⟩⟩

/-- All output coordinates except the single padded degree. -/
def pairSlot (A : HodgeData (systems W h d R I X O).shape H) (b : Bool) (l : O.α) :
    Bool × Mon A.outputVariables.α (2 * R - 1) :=
  (b, ⟨(A.outputColumns l).val, (A.outputColumns l).prop.le⟩)

theorem pairSlot_forall (k : ℤ) (q : (S₀).Out → ℂ) :
    (∀ j : (S₀).Out, j.2.val.degree < (S₀).R → (j.2.val.degree : ℤ) < k → q j = 0) ↔
      ∀ b l, ((A.outputColumns l).val.degree : ℤ) < k → q (pairSlot A b l) = 0 := by
  constructor
  · exact fun h b l => h (pairSlot A b l) (A.outputColumns l).prop
  · rintro h ⟨b, m⟩ cut hm
    obtain ⟨l, hl⟩ := A.outputColumns.surjective ⟨m.val, cut⟩
    have eq : pairSlot A b l = (b, m) := by
      apply Prod.ext rfl
      apply Mon.ext
      exact congrArg Subtype.val hl
    rw [← eq]
    exact h b l (by rw [hl]; exact hm)

theorem pairSlot_translation (b : Bool) (l : O.α) :
    ((S₀).outMat (-E.output) *ᵥ pairOutputs A hR a o) (pairSlot A b l) =
      centredOut A E.output (o b) l := by
  have eq := (S₀).coeff_outPoly ((S₀).outMat (-E.output) *ᵥ pairOutputs A hR a o)
    b (pairSlot A b l).2
  rw [Shape.outPoly_outMat, neg_neg, pairOutputs_poly, ← shift_eq_translate] at eq
  exact eq.symm

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
