import SectionConjecture.LogBound.ValuedScan.Component
import SectionConjecture.LogBound.Frequency.Split

/-!
# The frequency scan at the receiving place

Equations (21.4) and (22.1). Use the same [S] matrices as for
the complex scan. Their transpose entries are checked directly since
no compatibility of conjugation with the valuation is needed.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedScan

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open Gain (Cut)
open scoped Classical Kronecker

open Schanuel.Window

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {P : ℕ} [NeZero P] (p : Fin P) (m : ι → ℕ) [∀ i, NeZero (m i)] (X : Reg ι)

/-- Both the selector and its adjoint have integral entries. -/
theorem selector {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] (f : J → I) :
    matrixMaxNorm (rd f) ≤ 1 ∧ matrixMaxNorm (rd f)ᴴ ≤ 1 := by
  constructor
  · refine (entrywiseNormBound_iff ..).mp ⟨zero_le_one, fun j i => ?_⟩
    rw [rd_apply]
    split <;> simp
  · refine (entrywiseNormBound_iff ..).mp ⟨zero_le_one, fun i j => ?_⟩
    rw [rd_adjoint_apply]
    split <;> simp

/-- The frequency cut with the register types exposed for bulk comparisons. -/
abbrev cutAt : Cut ((belt P m).prod X).toFrame ((aisle p m).prod X).toFrame
    ((rack m).prod X).toFrame := Frequency.split p m X

/-- The four matrices of every frequency cut are integral on the
passive extension, even when the register grows. -/
theorem integral : Integral (W := W) (cutAt p m X) := by
  refine .of_forall fun i => ?_
  change matrixMaxNorm (blot p m X i) ≤ 1 ∧ matrixMaxNorm (blot p m X i)ᴴ ≤ 1 ∧
    matrixMaxNorm (Window.read p m X i) ≤ 1 ∧ matrixMaxNorm (Window.read p m X i)ᴴ ≤ 1
  have e : blot p m X i =
      (rd (Prod.map (seat p (m i)) (id : X i → X i)))ᴴ := by
    rw [← rd_tensor, conjTranspose_kronecker, conjTranspose_one]
    rfl
  rw [e, conjTranspose_conjTranspose, Window.read, see, rd_tensor]
  exact ⟨(selector _).2, (selector _).1, selector _⟩

omit [HasFullValueGroup] in
/-- At every index the ambient register contains exactly `P` presents. -/
theorem ratio (P : ℕ) [NeZero P] (i : ι) :
    ((belt P m).prod X).bulk i / ((rack m).prod X).bulk i = (P : ℝ) := by
  rw [div_eq_iff (((rack m).prod X).bulk.pos i).ne']
  change ((belt P m).toFrame.prod X).dim i = P * ((rack m).toFrame.prod X).dim i
  rw [Presentation.Frame.dim_prod, Presentation.Frame.dim_prod, belt_dim, mul_assoc]

/-- The dimension change to a present is legitimate at fixed `P`. -/
theorem fits (P : ℕ) [NeZero P] (W : ValuedEnvironment ι) :
    W.Fits ((belt P m).prod X).bulk ((rack m).prod X).bulk :=
  ValuedGain.fits (.of_forall (ratio m X P))

variable [ValuedLatticeLaws] {m X}

/-- Take the nonpast restriction and then project away the future. -/
def scan (z : ValuedOriginComponent W ((belt P m).prod X)) :
    ValuedOriginComponent W ((rack m).prod X) :=
  extract (cutAt p m X) (integral p m X) (fits m X P W) z

/-- Exact formula for the lattice of the scan. -/
theorem scan_val (z : ValuedOriginComponent W ((belt P m).prod X)) :
    (scan p z).val =
      (ValuedGain.present (cutAt p m X) z.val).rescale (fits m X P W) := rfl

/-- The operator includes both boundary windows and preserves unused wires. -/
theorem scan_origin :
    scan p (valuedComponentOrigin W ((belt P m).prod X)) =
      valuedComponentOrigin W ((rack m).prod X) :=
  extract_origin _ _ _

end
end SectionConjecture.LogBound.ValuedScan
