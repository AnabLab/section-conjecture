import SectionConjecture.LogBound.FullRows.Leaf

/-!
# Moving the last gate along a permutation of the ports

trmean.tex l.22–31 and flagpivot.tex l.55–99: the last gate `L_e = D_e J_e b_{e,γ}` (`lastGate`) is
the final scalar operations on the scalar register, reindexed to the ports of the modem, followed on
the right by the permutation `b` to the nominated coordinates. When the ports are identified with
the coordinates of a window (the present identification `U`), the identification must act on the
*left* of the last gate, and `b` stays on the right. Replacing only `b` would need a commutation that
is not available.

* `lastGate_trans`: `lastGate (eL.trans U) DJ (b.trans U) = glPerm U * lastGate eL DJ b`, for a
  permutation `U` of the ports.
* `lastGate_reindex`: along an equivalence `U : P ≃ P'` of port types, with the conjugated
  permutation, the last gate is the reindexed last gate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux Groups Matrix

variable {J P P' H S : Type} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  [Fintype H] [DecidableEq H] [Fintype S] [DecidableEq S]

/-- **The present identification acts on the left of the last gate.** -/
theorem lastGate_trans (eL : H × S ≃ P) (DJ : Air J qbar S) (b U : Equiv.Perm P) :
    lastGate (eL.trans U) DJ (b.trans U) = glPerm _ U * lastGate eL DJ b := by
  apply Units.ext
  change reindex (eL.trans U) (eL.trans U) (glTens (1, DJ)).val * (b.trans U).pmat _ =
    U.pmat _ * (reindex eL eL (glTens (1, DJ)).val * b.pmat _)
  rw [Equiv.reindex_pmat, Equiv.reindex_pmat, Equiv.symm_trans, Equiv.pmat_trans,
    Equiv.pmat_trans, Equiv.pmat_trans]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U.symm.pmat _) (U.pmat _), Equiv.pmat_symm_mul, Matrix.one_mul]

/-- **The last gate along an equivalence of port types**: with the permutation `b` conjugated to
the new ports, the last gate reindexed along `U` is the reindexed last gate. -/
theorem lastGate_reindex (eL : H × S ≃ P) (DJ : Air J qbar S) (b : Equiv.Perm P) (U : P ≃ P') :
    lastGate (eL.trans U) DJ ((U.symm.trans b).trans U) = glReindex U (lastGate eL DJ b) := by
  apply Units.ext
  change reindex (eL.trans U) (eL.trans U) (glTens (1, DJ)).val *
      ((U.symm.trans b).trans U).pmat _ =
    reindex U U (reindex eL eL (glTens (1, DJ)).val * b.pmat _)
  rw [Equiv.reindex_pmat, Equiv.reindex_pmat, Equiv.reindex_pmat, Equiv.symm_trans,
    Equiv.pmat_trans, Equiv.pmat_trans, Equiv.pmat_trans, Equiv.pmat_trans]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U.symm.pmat _) (U.pmat _), Equiv.pmat_symm_mul, Matrix.one_mul]

end

end SectionConjecture.LogBound.FullRows
