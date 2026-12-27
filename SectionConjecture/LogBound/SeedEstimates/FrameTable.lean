import SectionConjecture.LogBound.SeedEstimates.SaturatedCentre
import SectionConjecture.LogBound.SeedEstimates.FinDet

/-!
# The numbered frame in the actual table

On a fixed finite numbering, the transported change to the table is the
permutation into the same ordinary columns. This identifies the flag on
a shared vertex in the coordinates used by the two incident arrows.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Nonstandard
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds
open FlagInterpolation (push std)
open ScalarCopy.Labels (columns)

variable {Z : FI} {m : ℕ}

private theorem tableChange_basisMap_entry (i : Fin m ≃ Z.α) (j : Z.α) (k : Fin m) :
    ∀ᵂ M, ∀ [IndexWorld M] (e : Z.α ≃ (columns Z).E), (∀ j, ☆(⬡(e j) = j)) →
      asMat ℂ (columns Z).E (Fin m) (tableChange (Z := Z) (basisMap ℂ i)) (e j) k =
        basisMap (★ℂ) (i.trans e) (e j) k := by
  eventually M =>
  intro _ e he
  have hm := ‡(natCast_star m)
  have hk := ‡(natCast_star k.val)
  have tk := toIx_fin k
  unfold Ix.value at tk
  have h : asMat ℂ (columns Z).E (Fin m) (tableChange (Z := Z) (basisMap ℂ i)) (e j) k =
      ☆(basisMap ℂ i j k) := by
    rw [asMat_apply]
    unfold tableChange
    lin_transfer [hm, hk, tk, he j]
    intros
    simp only [Nat.cast_id] at *
    subst_vars
    simp only [Displaced.atIx_self]
    rename_i ht
    rw [Fin.ext ht]
  rw [basisMap_apply (★ℂ), Equiv.trans_apply, h]
  by_cases eq : j = i k
  · rw [ite_eq_left (congrArg e eq), basisMap_apply ℂ, ite_eq_left eq]
    lin_transfer
    rfl
  · rw [ite_eq_right (e.injective.ne eq), basisMap_apply ℂ, ite_eq_right eq]
    lin_transfer
    rfl

/-- The fixed change of coordinates from a numbering is the permutation into
the actual columns, for every identification that reads the ordinary indices. -/
theorem tableChange_basisMap (i : Fin m ≃ Z.α) :
    ∀ᵂ M, ∀ [IndexWorld M] (e : Z.α ≃ (columns Z).E), (∀ j, ☆(⬡(e j) = j)) →
      asMat ℂ (columns Z).E (Fin m) (tableChange (Z := Z) (basisMap ℂ i)) =
        basisMap (★ℂ) (i.trans e) := by
  refine (Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun k =>
    tableChange_basisMap_entry (Z := Z) i j k).mono ?_
  intro M H _ _ e he
  ext a k
  obtain ⟨j, rfl⟩ := e.surjective a
  exact H j k e he

/-- The table flag is the push of the external frame at the ordinary indices.
The expression uses the same active columns for each edge through this vertex. -/
theorem fin_table_star (i : Fin m ≃ Z.α) (d : Fin m → ℤ) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [Fintype (columns Z).E]
      (e : Z.α ≃ (columns Z).E), (∀ j, ☆(⬡(e j) = j)) →
      ∀ A : ★(Matrix (Fin m) (Fin m) ℂ),
        asFlt ℂ (columns Z).E ✧(push (basisMap ℂ i) (push A (std d))) =
          push (basisMap (★ℂ) (i.trans e)) (push (Matrix.of fun k l : Fin m => ☆(A k l)) (std d)) := by
  eventually M =>
  intro _ _ _ e he A
  have hw := ‡(tableChange_push (Z := Z) (basisMap ℂ i) d (fun A _ => A)) A (0 : ★ℂ)
  rw [‡(tableChange_basisMap (Z := Z) i) e he] at hw
  rw [← ‡(fin_flag_star d) A]
  refine Eq.trans ?_ (Eq.trans hw.symm ?_)
  · congr 1
    lin_transfer
    rfl
  · congr 2
    unfold famGerm
    lin_transfer
    rfl

end SectionConjecture.LogBound.SeedEstimates
