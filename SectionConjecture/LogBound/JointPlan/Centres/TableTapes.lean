import SectionConjecture.LogBound.JointPlan.Centres.OriginalMatch

/-!
# Doubt 3: the table tapes at the internal centre (periods and table change)

Doubt 3 of #3672, S2, `StandardTree` item 4 and the output in table coordinates (part of #2721).
The table tape of a retained lift is the ordinary `sp` flag of the specialized step, pushed by the
period matrix at that lift and the fixed rational change to the table coordinates. At an internal
index of the retained set, the externalized table tape is the externalized `sp` flag pushed by
the externalized matrices.

* `push_asFlt`: externalization commutes with pushing by a product of transferred matrices.
* `table_asFlt`: the table tape at the internal index.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.TableTapes

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups PeriodBounds
open Nonstandard
open FlagInterpolation hiding ht Maps
open Active.Stage (test)
open ScalarCopy.Labels (columns)

variable {Z : FI}

/-- Externalization commutes with pushing by the product of a fixed matrix `b` and a transferred
family `P`. -/
theorem push_asFlt (b : Matrix Z.α Z.α ℂ) (P : ℕ → Matrix Z.α Z.α ℂ) (G : ℕ → Tape ℂ Z.α) :
    ∀ᵂ M, ∀ [BaseArith M] [IndexWorld M] [Fintype (columns Z).E] (i : ★ ℕ),
      push (asMat ℂ (columns Z).E (columns Z).E ✧b *
          asMat ℂ (columns Z).E (columns Z).E ✧(P i)) (asFlt ℂ (columns Z).E ✧(G i)) =
        asFlt ℂ (columns Z).E ✧(push (b * P i) (G i)) := by
  eventually M =>
  intro _ _ _ i
  obtain ⟨B, hB⟩ : ∃ B : iMat ℂ (columns Z).E (columns Z).E, B = ✧b := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : iMat ℂ (columns Z).E (columns Z).E, Q = ✧(P i) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : iFlt ℂ (columns Z).E, F = ✧(G i) := ⟨_, rfl⟩
  rw [← hB, ← hQ, ← hF, ‡(asMat_mul ℂ) _ _ _ B Q, ‡(asFlt_push ℂ) _ _ _ F]
  congr 1
  rw [hB, hQ, hF]
  transfer
  rfl

/-- **The table tape at the internal index.** If the table tape `eA n` of every retained lift is
the ordinary `sp` flag `G n` pushed by the period matrix `P n` and the fixed table change `b`,
then at every internal index of the retained set the externalized table tape is the externalized
`sp` flag pushed by the externalized matrices. -/
theorem table_asFlt (b : Matrix Z.α Z.α ℂ) (P : ℕ → Matrix Z.α Z.α ℂ) (G eA : ℕ → Tape ℂ Z.α)
    (retained : Set ℕ) (htab : ∀ n ∈ retained, eA n = push (b * P n) (G n)) :
    ∀ᵂ M, ∀ [BaseArith M] [IndexWorld M] [Fintype (columns Z).E] (i : ★ ℕ), test retained i →
      push (asMat ℂ (columns Z).E (columns Z).E ✧b *
          asMat ℂ (columns Z).E (columns Z).E ✧(P i)) (asFlt ℂ (columns Z).E ✧(G i)) =
        asFlt ℂ (columns Z).E ✧(eA i) := by
  have hp := push_asFlt b P G
  eventually M =>
  intro _ _ _ i hi
  rw [(‡hp) i]
  congr 1
  unfold test at hi
  obtain ⟨E, hE⟩ : ∃ E : iFlt ℂ (columns Z).E, E = ✧(eA i) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : iFlt ℂ (columns Z).E, F = ✧(push (b * P i) (G i)) := ⟨_, rfl⟩
  rw [← hE, ← hF]
  transfer [hi, hE, hF]
  subst hE hF
  exact (htab _ hi).symm

end

end SectionConjecture.LogBound.JointPlan.Centres.TableTapes
