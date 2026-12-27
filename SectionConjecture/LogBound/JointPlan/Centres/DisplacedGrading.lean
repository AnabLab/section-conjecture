import SectionConjecture.LogBound.SeedEstimates.FamilyFrames
import SectionConjecture.LogBound.JointPlan.Centres.GradingTapes

/-!
# The dormant display at a displaced centre

For #2721, trmark 122–161. The ordinary Hodge range bounds the grading at the
retained complex lift. Conjugation by the fixed Betti change then reads the
dormant table directly, without any algebraic return at the displaced point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.TableTapes

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open FlagInterpolation (Tape push push_mul Fits)
open Active.Stage (test)
open ScalarCopy.Labels (columns)

private theorem conjugate_quiescent {I K : Type} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (b H : GL I K) {N : ℕ} (h : Casts H N) :
    quiescent (b * H * b⁻¹) = push b.val (quiescent H) := by
  obtain ⟨g, d, hg, _⟩ := h
  have hc : DiagonalGrading (b * H * b⁻¹) (b * g) d := by
    rw [DiagonalGrading, weightedBasisHom_apply] at hg ⊢
    rw [hg, _root_.mul_inv_rev]
    simp only [_root_.mul_assoc]
  rw [hc.read, hg.read]
  change push _ (FlagInterpolation.std d) = push _ (push _ (FlagInterpolation.std d))
  rw [← push_mul, Units.val_mul]

local instance {I : Type} [DecidableEq I] [Fintype I] : Nonempty (MHS I) :=
  ⟨MHS.step _ 0⟩

/-- The entries of a fixed invertible change in the numbered table. -/
theorem column_val {Z : FI} (b : GL Z.α ℂ) :
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype (columns Z).E],
      (asGL ℂ (columns Z).E ✧b).val = asMat ℂ (columns Z).E (columns Z).E ✧b.val := by
  eventually M =>
  intro _ _
  rw [‡(asGL_val ℂ)]
  congr 1
  unfold columns
  transfer +merge
  rfl

/-- Both forms of the dormant identity for the same ordinary Hodge structures.
The labels of the table have already been chosen. -/
theorem displaced_dormant {Z : FI} (b : GL Z.α ℂ) (D : ℕ → PointComparison Z)
    (eD : ℕ → Tape ℂ Z.α) (retained : Set ℕ) (N : ℕ)
    (hf : ∀ l ∈ retained, Fits N (D l).M.F)
    (ht : ∀ l ∈ retained, eD l = push b.val (quiescent (D l).H)) :
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype (columns Z).E] (i : ★ℕ), test retained i →
      let c := asGL ℂ (columns Z).E ✧b
      let H := asGL ℂ (columns Z).E ✧((D i).H)
      let G := asFlt ℂ (columns Z).E ✧(eD i)
      Casts H N ∧ push c.val (quiescent H) = G ∧ quiescent (c * H * c⁻¹) = G := by
  have g := dormant_asFlt (Z := Z) b.val (fun l => (D l).H) eD retained ht
  eventually M =>
  intro _ _ i hi
  have c : Casts (asGL ℂ (columns Z).E ✧((D i).H)) N := by
    have v := ‡casts_mhs (columns Z).E ✧((D i).M) N (by
      unfold test at hi
      unfold columns
      lin_transfer [hi, ‡(SeedEstimates.natCast_star N)]
      intros
      subst_vars
      simpa using hf _ (by assumption))
    convert v.1 using 1
    congr 1
    unfold columns PointComparison.H
    transfer +merge
    rfl
  have r := ‡g i hi c
  dsimp only
  rw [conjugate_quiescent _ _ c, ‡(column_val (Z := Z) b)]
  exact ⟨c, r, r⟩

end SectionConjecture.LogBound.JointPlan.Centres.TableTapes
