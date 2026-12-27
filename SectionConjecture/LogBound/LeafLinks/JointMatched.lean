import SectionConjecture.LogBound.LeafLinks.JointPump
import SectionConjecture.LogBound.FullRows.LeafMatched

/-!
# The stationary scalar and the matched moving gates at the receiver

Proof-InternalSpecialization §1 and trwindow 209–221. Read the moving
factor at all rotations and the scalar at a single tuple. Compare the
arrays after pulling them back to their physical registers. The right
factor of each prepared point is the permutation of its own bank.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open Matrix OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds
open Puiseux Groups HodgeBounds.FourierGates FullRows
open PadicSchanuel.LocalWeights OAI.Analysis.PermutationMatrix
open scoped Kronecker

variable {X Y A X₁ Y₁ B₁ : Type} (n : ℕ) [NeZero n]
    [Fintype A] [DecidableEq A] [Fintype B₁] [DecidableEq B₁]
    [Fintype X₁] [DecidableEq X₁] [Fintype Y₁] [DecidableEq Y₁]
    {I L J F G K : Type} [Field F] [Field G] [Field K]
    [Fintype I] [Fintype L] [Fintype J]
    {r : X ≃ X₁} {t : Y ≃ Y₁} {js jc : I}
    {rel : Fin n × ((X × Y) × A) ≃ B₁}
    {φ : F →+* qbar} {χ : G →+* qbar} {ι : K →+* qbar} {ψ : I ↪ J} {ξ : L ↪ J}
    {g : Air I F X₁} {h : Air L G Y₁} {u : Air J K B₁}
    {W : Type} [NormedField W] [CompleteSpace W] {σ : qbar →+* W} {z : J → W}

local notation "gate₁" => jointPump n r t js jc rel φ χ ψ ξ g h

/-- Read the descended array in physical order. The two evaluations
use their own coefficient fields and restrictions of the bank tuple. -/
theorem evalM_jointPump (hu : upU ι u = gate₁)
    (hg : AbsoluteM (σ.comp φ) (z ∘ ψ) g.val)
    (hh : AbsoluteM (σ.comp χ) (z ∘ ξ) h.val) :
    (evalM (σ.comp ι) z u.val).submatrix rel rel =
      ((evalM (σ.comp φ) (z ∘ ψ) (FourierPump.pump js jc 1 n 1 g.val) ⊗ₖ
        evalM (σ.comp χ) (z ∘ ξ) h.val) ⊗ₖ 1).submatrix
          (jointPorts n r t A) (jointPorts n r t A) := by
  let v := FourierPump.pumpU js jc 1 n 1 IsPrimitiveRoot.one g
  have hv : AbsoluteM σ (z ∘ ψ) (upU φ v).val :=
    (absoluteM_up φ σ _ v.val).mpr
      (FourierPump.absolute_pump_normed js jc 1 n 1 IsPrimitiveRoot.one hg)
  have hs : AbsoluteM σ (z ∘ ξ) (upU χ h).val := (absoluteM_up χ σ _ h.val).mpr hh
  have he : evalM σ z ((sampledOp ψ ξ (upU φ v) (upU χ h)).val ⊗ₖ
      (1 : Matrix A A (Puiseux J qbar))) =
      (evalM (σ.comp φ) (z ∘ ψ) (FourierPump.pump js jc 1 n 1 g.val) ⊗ₖ
        evalM (σ.comp χ) (z ∘ ξ) h.val) ⊗ₖ 1 := by
    rw [evalM_kron_one, evalM_sampledOp _ σ hv hs]
    rfl
  rw [← evalM_up ι σ, ← upU_val, hu, jointPump, glReindex_val, glTens_val, Units.val_one, ← he]
  ext i j
  simp [evalM_apply, reindex_apply, v]

section Match

variable {X₂ Y₂ B₂ : Type} [Fintype B₂] [DecidableEq B₂]
    [Fintype X₂] [DecidableEq X₂] [Fintype Y₂] [DecidableEq Y₂]
    {I' L' J' F' G' K' : Type} [Field F'] [Field G'] [Field K']
    [Fintype I'] [Fintype L'] [Fintype J'] [DecidableEq I] [DecidableEq I']
    {r' : X ≃ X₂} {t' : Y ≃ Y₂} {js' jc' : I'}
    {rel' : Fin n × ((X × Y) × A) ≃ B₂}
    {φ' : F' →+* qbar} {χ' : G' →+* qbar} {ι' : K' →+* qbar}
    {ψ' : I' ↪ J'} {ξ' : L' ↪ J'}
    {g' : Air I' F' X₂} {h' : Air L' G' Y₂} {u' : Air J' K' B₂}
    [CharZero W] {σ' : qbar →+* W} {z' : J' → W} {ω : W}

local notation "gate₂" => jointPump n r' t' js' jc' rel' φ' χ' ψ' ξ' g' h'

/-- The physical matrices of the two banks agree. Different numberings
of both input pages are allowed, as are different variables and fields. -/
theorem evalM_jointPump_matched (hω : IsPrimitiveRoot ω n) (hj : js ≠ jc) (hj' : js' ≠ jc')
    (hu : upU ι u = gate₁) (hu' : upU ι' u' = gate₂)
    (hg : AbsoluteM (σ.comp φ) (z ∘ ψ) g.val) (hh : AbsoluteM (σ.comp χ) (z ∘ ξ) h.val)
    (hg' : AbsoluteM (σ'.comp φ') (z' ∘ ψ') g'.val)
    (hh' : AbsoluteM (σ'.comp χ') (z' ∘ ξ') h'.val)
    (hm : ∀ j : Fin n,
      (evalM (σ.comp φ) (FourierPump.phase js jc n 1 ω 1 (z ∘ ψ) j 0) g.val).submatrix r r =
      (evalM (σ'.comp φ') (FourierPump.phase js' jc' n 1 ω 1 (z' ∘ ψ') j 0) g'.val).submatrix r' r')
    (hs : (evalM (σ.comp χ) (z ∘ ξ) h.val).submatrix t t =
      (evalM (σ'.comp χ') (z' ∘ ξ') h'.val).submatrix t' t') :
    (evalM (σ.comp ι) z u.val).submatrix rel rel =
      (evalM (σ'.comp ι') z' u'.val).submatrix rel' rel' := by
  have hM := FourierPump.evalM_pump_eq js jc n 1 1 js' jc' 1 hj hj' hω
    IsPrimitiveRoot.one IsPrimitiveRoot.one hg hg' (r.symm.trans r') (by
      intro j b
      rw [Subsingleton.elim b 0, map_one, map_one]
      ext x y
      simpa using congrFun (congrFun (hm j) (r.symm x)) (r.symm y))
  rw [evalM_jointPump n hu hg hh, evalM_jointPump n hu' hg' hh', hM]
  ext ⟨a, ⟨x, y⟩, v⟩ ⟨b, ⟨x', y'⟩, w⟩
  have hy := congrFun (congrFun hs y) y'
  simp only [submatrix_apply, evalM_apply] at hy
  simp [jointPorts, singleHub, Matrix.kroneckerMap_apply, hy]

end Match

section Prepared

variable {D R P P' : Type} [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
    [Fintype P'] [DecidableEq P'] {J' K' : Type} [Fintype J'] [Field K']
    {U : Air J K P} {U' : Air J' K' P'}

omit [CompleteSpace W] [Fintype R] [DecidableEq R] in
private theorem evalM_prepared (s : K →+* W) (y : J → W) (e : R ≃ P) (V : Air J K P)
    (τ : Equiv.Perm P) :
    (evalM s y (V * glPerm (Puiseux J K) τ).val).submatrix e e =
      ((evalM s y V.val).submatrix e e).submatrix id (e.symm.permCongr τ) := by
  rw [Units.val_mul, glPerm_val, mul_pmat]
  ext x y
  simp [evalM_apply, Equiv.permCongr_apply]

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] (E : LocalPriceExtension p)
    {s : K →+* ℂ_[p]} {s' : K' →+* ℂ_[p]} {y : J → ℂ_[p]} {y' : J' → ℂ_[p]}
    {e : R ≃ P} {e' : R ≃ P'} {d : D ≃ P} {d' : D ≃ P'}
    {τ : Equiv.Perm P} {τ' : Equiv.Perm P'}

/-- Apply `evalM_jointPump_matched` at the receiver with a common
identification of receiver and physical registers. The permutation
condition is in the coordinates of `frozen_prep_eq`. It acts first,
so the prepared point is the product with the permutation on the right. -/
theorem frozen_prepared_congr
    (he : (evalM s y U.val).submatrix d d = (evalM s' y' U'.val).submatrix d' d')
    (hd : e.trans d.symm = e'.trans d'.symm)
    (hτ : e.symm.permCongr τ = e'.symm.permCongr τ')
    (ha : AbsoluteM s y (U * glPerm (Puiseux J K) τ).val)
    (hb : AbsoluteM s y (U * glPerm (Puiseux J K) τ).inv)
    (ha' : AbsoluteM s' y' (U' * glPerm (Puiseux J' K') τ').val)
    (hb' : AbsoluteM s' y' (U' * glPerm (Puiseux J' K') τ').inv) :
    frozenUnit E s y e (U * glPerm (Puiseux J K) τ) ha hb =
      frozenUnit E s' y' e' (U' * glPerm (Puiseux J' K') τ') ha' hb' := by
  refine frozenUnit_congr E ha hb ha' hb' ?_
  have h : (evalM s y U.val).submatrix e e = (evalM s' y' U'.val).submatrix e' e' := by
    have h₀ (x : R) : d.symm (e x) = d'.symm (e' x) := DFunLike.congr_fun hd x
    ext a b
    have h₁ := congrFun (congrFun he (d.symm (e a))) (d.symm (e b))
    simp only [submatrix_apply, Equiv.apply_symm_apply] at h₁
    rw [h₀, h₀] at h₁
    simpa only [submatrix_apply, Equiv.apply_symm_apply] using h₁
  rw [evalM_prepared, evalM_prepared, h, hτ]

end Prepared

end
end SectionConjecture.LogBound.LeafLinks
