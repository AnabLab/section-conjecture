import SectionConjecture.LogBound.LeafLinks.JointPump
import SectionConjecture.LogBound.FullRows.PointRows

/-!
# The collected pair as a point leaf

Trmean 23–35 and 190–206. Use the original Fourier operator on the
whole moving page. It has the full belt of the chosen day. The outer
leaf carries a single sample and a single branch. The scalar matrix
retains both of its variables and is independent of the belt index.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open Filter Matrix OAI.Analysis.MatrixNorm
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.FourierGates
open Schanuel Presentation Circuit Window VolumeComparison Puiseux Groups
open FullRows LeafGates
open scoped Kronecker

variable {I L J F G K : Type} [Field F] [Field G] [Field K]
    [Fintype I] [Fintype L] [Fintype J]

variable {X Y X' Y' A B : Type} (n : ℕ)
    (r : X ≃ X') (t : Y ≃ Y')
variable [NeZero n] [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (js jc : I) (rel : Fin n × ((X × Y) × A) ≃ B)
    (φ : F →+* qbar) (χ : G →+* qbar) (ψ : I ↪ J) (ξ : L ↪ J)
    (g : Air I F X') (h : Air L G Y')

/-- Delete only the two singleton indices of the outer leaf. -/
def eraseHub (V : Type) : Pump.Hub 1 1 V ≃ V :=
  (Equiv.uniqueProd _ (Fin 1)).trans (Equiv.uniqueProd V (Fin 1))

local notation "ord₀" => Equiv.trans (Equiv.symm (jointPorts n r t A)) rel

/-- The moving and scalar gates may be collected products in independent
sets of variables. The two coefficient maps are retained. -/
def jointPoint : PointLeaf 1 1 J B where
  I := I
  I' := L
  XM := Pump.Hub n 1 X'
  XS := Y'
  A := A
  ψM := ψ
  ψS := ξ
  gM := upU φ (FourierPump.pumpU js jc 1 n 1 IsPrimitiveRoot.one g)
  gS := upU χ h
  eM := ((eraseHub _).prodCongr (Equiv.refl A)).trans ord₀
  τ := 1

omit [Fintype J] in
private theorem pump_single (j k : J) {U : Type}
    [Fintype U] [DecidableEq U] (g : Air J qbar U) (a b : Pump.Hub 1 1 U) :
    FourierPump.pump j k (1 : qbar) 1 1 g.val a b =
      g.val (eraseHub U a) (eraseHub U b) := by
  apply HahnSeries.ext
  funext i
  change (Pump.kick qbar 1 (i j) ⊗ₖ (Pump.flag (1 : qbar) 1 (i k) ⊗ₖ coeffM g.val i)) a b =
    coeffM g.val i a.2.2 b.2.2
  simp [kroneckerMap_apply, Pump.kick, Pump.flag]
  rw [ite_eq_left (Subsingleton.elim _ _), Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _), one_mul]

variable (ι : K →+* qbar)

omit [Fintype J] in
/-- In the ambient field, before the template permutation, the full
arithmetic gate is exactly the one in the paired comparison. -/
theorem jointPoint_gate :
    (jointPoint n r t js jc rel φ χ ψ ξ g h).gate (ψ js) (ψ jc) 1 1 ι IsPrimitiveRoot.one =
      jointPump n r t js jc rel φ χ ψ ξ g h := by
  unfold PointLeaf.gate jointPoint
  simp only [leafGate, map_one, one_mul]
  apply Units.ext
  simp only [jointPump, glReindex_val, glTens_val, FourierPump.pumpU_val]
  ext a b : 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
    Prod.map, Equiv.refl_apply, pump_single, Equiv.apply_symm_apply]

end
end SectionConjecture.LogBound.LeafLinks
