import SectionConjecture.LogBound.PriceChange.Estimate
import SectionConjecture.LogBound.PriceChange.GateWithin

/-!
# Putting the ordinary steps on the full terminal register

Trwindow 314–355 and trcal 449–495. Extend the step on the active
page by the unchanged ancillary and remaining factors. The same
permutation places them at both endpoints, in the matrix used by
the route and in the stable displacement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.InitialMotions

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation Circuit CAT ShiftedLattice PriceChange
open scoped Kronecker

variable {ι : Type} {W : Env ι} {M X Z Y : ThermalReg W.thermalScale}
  (q : X ◇ Z ⇝ Y) (g : M ◇ X ⇝ M ◇ X)

/-- The step on an active page together with its passive factors. -/
def copiedGate : M ◇ Y ⇝ M ◇ Y :=
  let u : (M ◇ X) ◇ Z ⇝ M ◇ Y := assocG ⨟ (idG ⨷ q)
  invG u ⨟ (g ⨷ idG) ⨟ u

variable {q} (e : ∀ i, X i × Z i ≃ Y i) (hq : q = MatrixIso.perm e)

include hq in
/-- The copied matrix has exactly the two reindexings of the route on
the enlarged alphabet. -/
theorem copied_matrix (i : ι) :
    let f := (Equiv.prodAssoc (M i) (X i) (Z i)).trans ((Equiv.refl (M i)).prodCongr (e i))
    (copiedGate q g).mat i =
      Matrix.reindex f f ((g.mat i) ⊗ₖ (1 : Matrix (Z i) (Z i) ℂ)) := by
  intro f
  rw [copiedGate, hq, MatrixIso.perm_idG (A := M), MatrixIso.perm_par,
    MatrixIso.perm_assocG, MatrixIso.perm_seq]
  exact (Equiv.reindex_pmat (R := ℂ) f f _).symm

include hq in
/-- The extension preserves the bound on the matrix and its inverse. -/
theorem copied_within {a : ℝ} (h : ArchDecay.Within (W := W) g a) :
    ArchDecay.Within (W := W) (copiedGate q g) a := by
  have inner := padded_within (W := W) (Z := Z) h
  let p : M ◇ (X ◇ Z) ⇝ M ◇ Y := idG ⨷ q
  have align : copiedGate q g =
      invG p ⨟ (invG assocG ⨟ (g ⨷ idG) ⨟ assocG) ⨟ p := by
    change invG (assocG ⨟ p) ⨟ (g ⨷ idG) ⨟ (assocG ⨟ p) = _
    rw [invG_seq, Circuit.seq_assoc, Circuit.seq_assoc (invG assocG), Circuit.seq_assoc (g ⨷ idG)]
  have reorder : invG p = MatrixIso.perm
      (fun i => ((Equiv.refl (M i)).prodCongr (e i)).symm) := by
    rw [show p = idG ⨷ q from rfl, hq, MatrixIso.perm_idG, MatrixIso.perm_par,
      MatrixIso.perm_invG]
  have outer := TerminalBudget.Physical.perm_within
    (T := M ◇ Y) (fun i => ((Equiv.refl (M i)).prodCongr (e i)).symm) inner
  rw [← reorder, invG_invG] at outer
  rw [align]
  exact outer

variable (q) [OperatorBounds] [Stabilize.{1,1}]

/-- The passive state at the two ends is identical, so the distance
reduces to that of the original step. -/
theorem copied_distance (x y : Stable (Cell W) X) (z : Stable (Cell W) Z) :
    dist (run (copiedGate q g) (basePt M ⊠ run q (x ⊠ z))) (basePt M ⊠ run q (y ⊠ z)) =
      dist (run g (basePt M ⊠ x)) (basePt M ⊠ y) := by
  let u : (M ◇ X) ◇ Z ⇝ M ◇ Y := assocG ⨟ (idG ⨷ q)
  have lift (v : Stable (Cell W) X) :
      basePt M ⊠ run q (v ⊠ z) = run u ((basePt M ⊠ v) ⊠ z) := by
    rw [show u = assocG ⨟ (idG ⨷ q) from rfl, run_seq, run_assoc, run_par, run_id]
  rw [lift, lift, show copiedGate q g = invG u ⨟ (g ⨷ idG) ⨟ u from rfl,
    run_seq, run_inv, run_seq, dist_run, run_par, run_id, dist_pack_right]

end SectionConjecture.LogBound.InitialMotions
