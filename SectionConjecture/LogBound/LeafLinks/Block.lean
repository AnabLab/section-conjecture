import SectionConjecture.LogBound.FinitePanels.Scan

/-!
# Passive tray for a row of sampled gates

Trwindow 209–221, S10. Tensoring the whole sampled belt with the identity
on the tray agrees with tensoring each sample separately, after reassociating
the three registers.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit
open OAI.Analysis.MatrixNorm
open scoped Kronecker

/-- The identity on the last register can be carried inside each diagonal
block. The two associators put the belt index first in the resulting gate. -/
theorem block_tensor_id_assoc {ι : Type} {w : ValuedScale ι} {B X D : Safe w}
    (M : ∀ i, B i → Matrix (X i) (X i) ℂ)
    (g : B ◇ X ⇝ B ◇ X) (v : B ◇ X ◇ D ⇝ B ◇ X ◇ D)
    (hg : ∀ i, g.mat i = rowBlockDiagonal (M i))
    (hv : ∀ i, v.mat i = rowBlockDiagonal fun j =>
      M i j ⊗ₖ (1 : Matrix (D i) (D i) ℂ)) :
    v = invG assocG ⨟ (g ⨷ idG) ⨟ assocG := by
  apply AdmissibleGate.ext
  funext i
  rw [hv, AdmissibleGate.mat_seq, AdmissibleGate.mat_seq, AdmissibleGate.mat_assocG,
    AdmissibleGate.mat_par, AdmissibleGate.mat_idG, hg]
  let e := Equiv.prodAssoc (B i) (X i) (D i)
  change _ = e.pmat ℂ * (rowBlockDiagonal (M i) ⊗ₖ (1 : Matrix (D i) (D i) ℂ)) * e.symm.pmat ℂ
  rw [← Equiv.reindex_pmat]
  ext ⟨j, x, d⟩ ⟨k, y, d'⟩
  simp [e, Matrix.reindex_apply, Matrix.kroneckerMap_apply, rowBlockDiagonal_apply, ite_mul]

end SectionConjecture.LogBound.LeafLinks
