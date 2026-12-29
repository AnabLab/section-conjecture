import SectionConjecture.LogBound.PlaneAnchor.LimitWeight
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Assemble the limit fibres in one rational marking

`limit_panel` packages given mixed Hodge structures, one for each mark, into a panel over a
given arithmetic system with given period matrices (C2.13 of the plan on issue #2721). The
shifts between marks over one point are morphisms of the fibres: they carry the flags to each
other by the period identity, and the weights to each other by the frame identity, since the
local residue depends only on the underlying point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FlagInterpolation

local notation "φ" => algebraMap ℚ ℂ

/-- Package the geometric limit fibres in the prescribed quotient marking.
The local residue N is chosen at the underlying point. The rational change
g takes that fixed local frame to the marking of the arithmetic system. -/
theorem limit_panel {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    (X : ArithmeticSystem 2 H n) (P : H.Mark → GL n ℂ)
    (M : H.Mark → MHS n) (N : H.Pt → Matrix n n ℚ) (g : H.Mark → GL n ℚ) (d : n → ℤ)
    (period : ∀ s t (e : H.loc s = H.loc t),
      P t = GeneralLinearGroup.map φ (X.shift s t e) * P s)
    (frame : ∀ s t (e : H.loc s = H.loc t), g t = X.shift s t e * g s)
    (flag : ∀ s, (M s).F = push (P s).val (std d))
    (weight : ∀ s i, (M s).W i =
      (LimitWeight.weight ((N (H.loc s)).map φ).mulVecLin i).map
        ((g s).val.map φ).mulVecLin)
    (constant : ∀ s t, (M s).W = (M t).W) :
    ∃ Y : Panel 2 H n, Y.toArithmeticSystem = X ∧ Y.P = P ∧ Y.fiber = M ∧
      (∀ s, (Y.fiber s).F = push (Y.P s).val (std d)) ∧
      ∀ s i, (LimitWeight.weight ((N (H.loc s)).map φ).mulVecLin i).map
        ((g s).val.map φ).mulVecLin ≤ (Y.fiber s).W i := by
  let Y : Panel 2 H n :=
    { toArithmeticSystem := X
      fiber := M
      weight := constant
      morph := fun s t e => by
        refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩, fun i => ?_, fun i => ?_⟩
        · have h : (g t).val.map φ = (X.shift s t e).val.map φ * (g s).val.map φ := by
            rw [frame s t e, Units.val_mul, Matrix.map_mul]
          rw [weight s, weight t, ← e, h, mulVecLin_mul, Submodule.map_comp]
        · have h : (P t).val = (X.shift s t e).val.map φ * (P s).val :=
            congrArg Units.val (period s t e)
          rw [flag s, flag t, h, push_mul]
          exact le_rfl
      P := P
      P_eq := period }
  exact ⟨Y, rfl, rfl, rfl, flag, fun s i => (weight s i).ge⟩

end SectionConjecture.LogBound.PlaneAnchor
