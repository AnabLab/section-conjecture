import SectionConjecture.LogBound.LeafLinks.Bridge

/-!
# A fixed coordinate order for the spare register

Proof-TemplateProducts §4. The trailing spare factor is the first
digit, of width zero. Its position is chosen on the registers before
specifying either prices or a thermal system.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit

variable {ι : Type} {g : ℕ}

section Coordinates

variable {X : Reg ι} (D : Fin g → Reg ι) (B : Reg ι)
    (π : ∀ i, (∀ j, D j i) × B i ≃ X i)

/-- Undo the display, swap its two factors and prepend the spare digit. -/
def spareSwap (i : ι) : X i ≃ ∀ j, ((Fin.cons B D : Fin (g + 1) → Reg ι) j) i :=
  ((π i).symm.trans (Equiv.prodComm _ _)).trans
    (Fin.consEquiv fun j => ((Fin.cons B D : Fin (g + 1) → Reg ι) j) i)

theorem spareSwap_zero (i : ι) (x : X i) :
    spareSwap (X := X) D B π i x 0 = ((π i).symm x).2 :=
  rfl

theorem spareSwap_succ (i : ι) (x : X i) (j : Fin g) :
    spareSwap (X := X) D B π i x j.succ = ((π i).symm x).1 j :=
  rfl

end Coordinates

variable {b : ChargeScale ι} {s : ι → Side}
    {p : ∀ i, ThermalPrice.Thermal (b.t i)} {X : Safe b.arch}
    [OperatorBounds] (L : FlagTests.FlagTemplateLaws (.arch b s p))
    (T : GHZ.System (b.env s p)) (hs : b.step = b.eps)

open ArchProducts

local notation "C" => PriceSystem.arch b s p

include L hs in
/-- The display in the cell has the same explicit digit coordinates
at every temperature, including the spare origin at position zero. -/
theorem toCell_spareSwap (D : Fin g → Safe b.arch) (B : Safe b.arch) (u : Fin g → ℝ)
    (hw : ∀ j, (D j).Warm) (hd : ∀ j, (D j).toReg.Dyadic) (hu : ∀ j, 0 ≤ u j)
    (π : ∀ i, (TapTemplates.row D ◇ B) i ≃ X i) :
    let A : Fin (g + 1) → Reg ι := Fin.cons B.toReg (fun j => (D j).toReg)
    let φ := spareSwap (X := X.toReg) (fun j => (D j).toReg) B.toReg π
    (run (AdmissibleGate.perm π)
      (ValuedProducts.templates (C) D u ⊠ hallO (C) B)).toCell =
      run (MatrixIso.perm (X := row fun j => (A j).post b.climate) (Y := X.post)
        fun i => (φ i).symm)
        (templates T (fun j => (A j).post b.climate) (Fin.cons 0 u)) := by
  intro A φ
  let F := fun j => (A j).post b.climate
  let R := fun j => (D j).post
  let e (i : ι) : (B.post ◇ row R) i ≃ row F i := Fin.consEquiv fun j => F j i
  have he : run (MatrixIso.perm (X := row F) (Y := B.post ◇ row R) fun i => (e i).symm)
      (templates T F (Fin.cons 0 u)) = cellO (b.env s p) B.post ⊠ templates T R u := by
    rw [templates, Fin.cons_zero, Fin.tail_cons]
    change run _ (run (MatrixIso.perm (X := B.post ◇ row R) (Y := row F) e)
      (T.ghz B.post 0 0 ⊠ templates T R u)) = _
    rw [T.ghz_zero]
    exact run_inv (X := Cell (b.env s p)) (MatrixIso.perm (X := B.post ◇ row R) (Y := row F) e) _
  rw [Zone.toCell_run, Zone.toCell_pack, Zone.toCell_hallO, toCell_templates L T hs D u hw hd hu]
  have h := congrArg (fun x => run (MatrixIso.perm (X := (TapTemplates.row D ◇ B).post)
    (Y := X.post) π) (run swapG x)) he
  rw [run_swap, ← run_seq, ← run_seq, MatrixIso.perm_swapG, MatrixIso.perm_seq,
    MatrixIso.perm_seq] at h
  exact h.symm

end
end SectionConjecture.LogBound.LeafLinks
