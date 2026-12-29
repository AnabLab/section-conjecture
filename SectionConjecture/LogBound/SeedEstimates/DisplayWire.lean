import SectionConjecture.LogBound.SeedEstimates.IssuedBetti
import SectionConjecture.LogBound.SeedEstimates.ResetOrder

/-!
# Keep the ordered columns of the measured return

Trmark 372–378. The final cold edge has already put the output in
the displayed integral basis. Only the names of the columns change
between the measurement and the grid.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid MatrixApprox
open scoped Grid

private theorem same_order_square :
    ∀ᵂ M, ∀ [WireKit M] {X Y : Wire} {w : Hom Y X} {f : Hom X X} {g : Hom Y Y},
      Y = X → SameHom w (Hom.id X) → SameHom f g → f.comp w = w.comp g := by
  eventually M =>
  intro _ X Y w f g eq hw h
  subst Y
  unfold SameHom at hw h
  have e : w = Hom.id X := by
    transfer +merge [hw]
    exact eq_of_heq hw
  rw [e, Hom.id_comp, Hom.comp_id]
  transfer +merge [h]
  exact eq_of_heq h

/-- Both descriptions of the marked output use the same words, even
when the evaluation and the scalar labels have different index types. -/
theorem Coordinates.display_wire (i : FI) :
    ∀ᵂ M, ∀ [BandRules M] {I J : Type} [FrameIx I] [FrameIx J]
      [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (e : i.α ≃ I) (j : i.α ≃ J), Coordinates i e → Coordinates i j →
      ∀ (K : Band) (u : iGL ℤ_[2] I) (P : ★(GL i.α ℤ_[2])),
      ☆((⟨⬡(ixOf I), u⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,P⟩) →
      ∃ (v : iGL ℤ_[2] J) (w : Hom (K.line J) (K.line I)),
        ☆((⟨⬡(ixOf J), v⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,P⟩) ∧
        K.line J = K.line I ∧ SameHom w (Hom.id (K.line I)) ∧
        (K.pMap (asGL ℤ_[2] I u).val).comp w =
          (K.zMap (basisMap (★ℤ) (j.symm.trans e))).comp (K.pMap (asGL ℤ_[2] J v).val) := by
  have entry (x : i.α × i.α) : ∀ᵂ M,
      ☆(⬡(☆(1 : Matrix i i ℤ)) x.1 x.2) = if x.1 = x.2 then (1 : ★ℤ) else 0 := by
    by_cases h : x.1 = x.2
    · eventually M =>
      rw [ite_eq_left h]
      transfer +merge
      rw [h, Matrix.one_apply_eq]
    · eventually M =>
      rw [ite_eq_right h]
      transfer +merge
      exact Matrix.one_apply_ne h
  have all := Filter.eventually_all.mpr entry
  eventually M =>
  intro _ I J _ _ _ _ _ _ e j he hj K u P hu
  obtain ⟨v, hv⟩ : ∃ v : iGL ℤ_[2] J,
      ☆((⟨⬡(ixOf J), v⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,P⟩) := by
    transfer +merge [hj.1]
    subst_vars
    exact ⟨_, rfl⟩
  obtain ⟨β, hβ, entries⟩ := ‡(Coordinates.matrix_entries i i ℤ) j e hj he ☆(1 : Matrix i i ℤ)
  have ident : asMat ℤ I J β = basisMap (★ℤ) (j.symm.trans e) := by
    ext r c
    obtain ⟨r,rfl⟩ := e.surjective r
    obtain ⟨c,rfl⟩ := j.surjective c
    rw [entries, basisMap_apply (★ℤ), Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [‡all (r,c)]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have hw : SameHom (K.zMap (asMat ℤ I J β)) (Hom.id (K.line I)) := by
    rw [← Band.zMap_one K I, ‡(asMat_one ℤ) I, Band.zMap_asMat, Band.zMap_asMat]
    unfold SameHom Band.mapZ
    transfer +merge [hβ]
    cases hβ
    rfl
  have hK : K.line J = K.line I := congrArg K.wire (hj.1.trans he.1.symm)
  refine ⟨v, K.zMap (asMat ℤ I J β), hv, hK, hw, ?_⟩
  rw [← ident]
  refine ‡same_order_square hK hw ?_
  rw [‡(asGL_val ℤ_[2]), ‡(asGL_val ℤ_[2]), Band.pMap_asMat, Band.pMap_asMat]
  unfold SameHom Band.mapP
  transfer +merge [hu, hv]
  cases hu
  cases hv
  rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
