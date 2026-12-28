import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import SectionConjecture.LogBound.PeriodFlags.ConstantPanelQuotient
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# The coordinate Kummer panels in their ordered frames

Step 7a on #2721. The direct sum of the Kummer panels of the units `y j`, indexed by
`Fin h × Fin 2`, with the two coordinates of the `j`-th summand at `(j, 0)` and `(j, 1)` in both
the rational Betti and the de Rham frame. It is built by adjoining one summand at a time and
reindexing by a quotient with a permutation matrix (`constant_panel_quotient`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence MatrixApprox
open Matrix Function
open scoped Kronecker
open PeriodBounds MarkedSystems FormalFlags
open KummerPanel

variable {H : Hall} {h : ℕ}

private lemma matInl_eq_basisMap {n m R : Type} [CommRing R] [DecidableEq n] [DecidableEq m] :
    Groups.matInl n m R = basisMap R (Sum.inl : n → n ⊕ m) := by
  ext (i | i) j <;> simp [Groups.matInl, basisMap_apply, one_apply]

private lemma matInr_eq_basisMap {n m R : Type} [CommRing R] [DecidableEq n] [DecidableEq m] :
    Groups.matInr n m R = basisMap R (Sum.inr : m → n ⊕ m) := by
  ext (i | i) j <;> simp [Groups.matInr, basisMap_apply, one_apply]

/-- The direct sum of `h` sound panels of rank two, in the frame indexed by `Fin h × Fin 2`:
the coordinates of the `j`-th summand are `(j, 0)` and `(j, 1)` in both frames. -/
theorem exists_sum_frame (P : Fin h → Panel 2 H (Fin 2)) (hP : ∀ j, (P j).Sound) :
    ∃ X : Panel 2 H (Fin h × Fin 2), X.Sound ∧
      ∀ j : Fin h, ∃ f : (P j).Map X,
        f.β = basisMap ℚ (fun l => (j, l)) ∧ f.dR = basisMap H.A (fun l => (j, l)) := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.holds
  let : Clarity := Clarity.holds
  let : HorizontalClosure := HorizontalClosure.of_prerequisites
  induction h with
  | zero => exact ⟨Panel.powers 2 H _ 0, Panel.Sound.powers 2 H _ 0, fun j => j.elim0⟩
  | succ h ih =>
    obtain ⟨X, hX, hf⟩ := ih (fun j => P j.castSucc) (fun j => hP _)
    let S := X.sum (P (Fin.last h))
    let e : (Fin h × Fin 2) ⊕ Fin 2 ≃ Fin (h + 1) × Fin 2 :=
      (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueProd (Fin 2) (Fin 1)).symm).trans
        ((Equiv.sumProdDistrib _ _ _).symm.trans
          (Equiv.prodCongr finSumFinEquiv (Equiv.refl _)))
    obtain ⟨Q, q, hqβ, hqdR, hqe⟩ := constant_panel_quotient (0 : S.Map S) (by simp)
      (basisMap ℚ e) (Groups.mbij_basisMap e).2 (by
        rw [Panel.Map.zero_β, LinearMap.ker_eq_bot.mpr (Groups.mbij_basisMap e).1]
        ext v; simp)
    have hqdR' : q.dR = basisMap H.A e := by rw [hqdR, basisMap_map]
    refine ⟨Q, Panel.Sound.epi q hqe (hX.sum (hP _)), fun j => ?_⟩
    induction j using Fin.lastCases with
    | last =>
      refine ⟨q.comp (Panel.Map.inr X (P (Fin.last h))), ?_, ?_⟩
      · rw [Panel.Map.comp_β, Panel.Map.inr_β, hqβ, matInr_eq_basisMap, ← basisMap_comp]
        rfl
      · rw [Panel.Map.comp_dR, Panel.Map.inr_dR, hqdR', matInr_eq_basisMap, ← basisMap_comp]
        rfl
    | cast i =>
      obtain ⟨f, hfβ, hfdR⟩ := hf i
      refine ⟨q.comp ((Panel.Map.inl X (P (Fin.last h))).comp f), ?_, ?_⟩
      · rw [Panel.Map.comp_β, Panel.Map.comp_β, Panel.Map.inl_β, hqβ, hfβ, matInl_eq_basisMap,
          ← basisMap_comp, ← basisMap_comp]
        rfl
      · rw [Panel.Map.comp_dR, Panel.Map.comp_dR, Panel.Map.inl_dR, hqdR', hfdR,
          matInl_eq_basisMap, ← basisMap_comp, ← basisMap_comp]
        rfl

/-- Form the sum of the coordinate panels, keeping the prescribed
indexing in the two frames. -/
theorem kummer_sum {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    (hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)) :
    ∃ X : Panel 2 H (Fin h × Fin 2), X.Sound ∧
      ∀ j : Fin h, ∃ f : (kummerPanel (hz j)).Map X,
        (∀ k l, f.β k l = if k = (j, l) then 1 else 0) ∧
        f.dR = f.β.map (algebraMap ℚ H.A) := by
  obtain ⟨X, hX, hf⟩ :=
    exists_sum_frame (fun j => kummerPanel (hz j)) (fun j => KummerPanel.sound (hz j))
  refine ⟨X, hX, fun j => ?_⟩
  obtain ⟨f, hβ, hdR⟩ := hf j
  exact ⟨f, fun k l => by rw [hβ, basisMap_apply], by rw [hdR, hβ, basisMap_map]⟩

end SectionConjecture.LogBound.PeriodFlags
