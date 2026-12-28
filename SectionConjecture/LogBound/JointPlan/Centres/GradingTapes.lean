import SectionConjecture.LogBound.JointPlan.Centres.TableTapes
import SectionConjecture.LogBound.SeedEstimates.OutputCase
import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalFiltration

/-!
# Dormant table tapes at the retained centre

For #2721, StandardTree item 4, the dormant equality in (P-b). Reflect an adapted basis of
the external grading into the world. The ordinary dormant flag is thus identified at the
tested lift using the stage grading alone. See also the forward direction for mixed Hodge
structures in OAI's `Availability.casts_mhs`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.TableTapes

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard
open FlagInterpolation hiding ht Maps
open Active.Stage (test)
open ScalarCopy.Labels (columns)
open SeedEstimates.CircleSeed (push_quiescent)

/-- If the external matrix is a grading, its quiescent flag is the externalization of
the internal quiescent flag. No prior choice of an ordinary diagonalization is needed. -/
theorem quiescent_asFlt :
    ∀ᵂ M, ∀ [BaseArith M] [IndexWorld M] (I : Type) [FrameIx I] [Fintype I]
      [DecidableEq I] (H : iGL ℂ I) {N : ℕ}, Casts (asGL ℂ I H) N →
        quiescent (asGL ℂ I H) = asFlt ℂ I ✧(quiescent H) := by
  eventually M =>
  rintro _ _ I _ _ _ H N ⟨g, d, hg, -⟩
  obtain ⟨B, rfl⟩ := ‡(asGL_surjective ℂ) I g
  obtain ⟨w, hw⟩ := ‡(asVec_surjective ℤ) I (fun i => (d i : ★ ℤ))
  have h : ☆(DiagonalGrading H B w) := by
    rw [DiagonalGrading, weightedBasisHom_apply,
      ‡(asGL_weightDiag ℂ) I w d ☆twoU twoU hw.symm (by rw [twoU_val]; transfer; rfl)] at hg
    lin_transfer [hg]
    rw [DiagonalGrading, weightedBasisHom_apply]
    exact id
  rw [hg.read]
  change push _ (std d) = _
  rw [‡(asFlt_std ℂ) I d w hw.symm, ‡(asGL_val ℂ), ‡(asFlt_push ℂ)]
  congr 1
  transfer [h]
  exact h.read.symm

variable {Z : FI}

/-- At a retained lift the table change sends the dormant flag of the transferred grading to
the externalized dormant tape. The equality of ordinary tapes is only needed on retained lifts. -/
theorem dormant_asFlt (b : Matrix Z.α Z.α ℂ) (H : ℕ → GL Z.α ℂ) (eD : ℕ → Tape ℂ Z.α)
    (retained : Set ℕ) (htab : ∀ l ∈ retained, eD l = push b (quiescent (H l))) :
    ∀ᵂ M, ∀ [BaseArith M] [IndexWorld M] [Fintype (columns Z).E]
      (i : ★ ℕ), test retained i → ∀ {N : ℕ}, Casts (asGL ℂ (columns Z).E ✧(H i)) N →
      push (asMat ℂ (columns Z).E (columns Z).E ✧b) (quiescent (asGL ℂ (columns Z).E ✧(H i))) =
        asFlt ℂ (columns Z).E ✧(eD i) := by
  eventually M =>
  intro _ _ _ i hi N c
  obtain ⟨Q, hQ⟩ : ∃ Q : iGL ℂ (columns Z).E, Q = ✧(H i) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : iMat ℂ (columns Z).E (columns Z).E, B = ✧b := ⟨_, rfl⟩
  rw [← hQ] at c ⊢
  rw [← hB, ‡quiescent_asFlt _ Q c, ‡(asFlt_push ℂ)]
  congr 1
  unfold test at hi
  rw [hB, hQ]
  transfer [hi]
  exact (htab _ hi).symm

/-- The same equality after an equivariant surjection to the transferred grading, such as
a change of marked Betti basis or a quotient at the central node. -/
theorem dormant_of_equivariant (b : Matrix Z.α Z.α ℂ) (H : ℕ → GL Z.α ℂ) (eD : ℕ → Tape ℂ Z.α)
    (retained : Set ℕ) (htab : ∀ l ∈ retained, eD l = push b (quiescent (H l))) :
    ∀ᵂ M, ∀ [BaseArith M] [IndexWorld M] [Fintype (columns Z).E]
      (i : ★ ℕ), test retained i → ∀ {N : ℕ}, Casts (asGL ℂ (columns Z).E ✧(H i)) N →
      ∀ {J : Type} [Fintype J] [DecidableEq J] {X : GL J (★ ℂ)} {m : ℕ}, Casts X m →
      ∀ f : Matrix (columns Z).E J (★ ℂ),
      f * X.val = (asGL ℂ (columns Z).E ✧(H i)).val * f → Function.Surjective f.mulVec →
      push (asMat ℂ (columns Z).E (columns Z).E ✧b * f) (quiescent X) =
        asFlt ℂ (columns Z).E ✧(eD i) := by
  have h := dormant_asFlt (Z := Z) b H eD retained htab
  eventually M =>
  intro _ _ _ i hi N c J _ _ X m cx f eq surj
  rw [push_mul, push_quiescent cx c eq surj]
  exact ‡h i hi c

end SectionConjecture.LogBound.JointPlan.Centres.TableTapes
