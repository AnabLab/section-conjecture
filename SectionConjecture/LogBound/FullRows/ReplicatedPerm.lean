import SectionConjecture.LogBound.FullRows.FrozenPerm
import SectionConjecture.LogBound.ArchOutput.Terminal

/-!
# The replicated terminal permutation in both readings

Trmean 190–205. Read the original active permutation after the
replication by the belt and the receiver's numbering of the ports.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Matrix OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Presentation Circuit FullRows ArchOutput
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open OAI.Analysis

variable {J L Y : Type} [Fintype J] [Field L] [Fintype Y] [DecidableEq Y]
    {n : ℕ}

/-- Read the terminal permutation on every copy of the physical belt. -/
theorem ArchOutput.LastAt.permutation {ι : Type} {W : Env ι}
    {X : ThermalReg W.thermalScale} {i : ι}
    (p : Port J L .arch) (rel : Fin n × X i ≃ Y) (π : ∀ j, Equiv.Perm (X j)) :
    LastAt p rel (MatrixIso.perm (X := X) (Y := X) π)
      (glPerm (Puiseux J L) (rel.permCongr ((Equiv.refl _).prodCongr (π i)))) := by
  have hg := AbsoluteGate.perm (σ := p.σ) (z := p.z)
    (rel.permCongr ((Equiv.refl (Fin n)).prodCongr (π i)))
  have e : ((rel.permCongr ((Equiv.refl (Fin n)).prodCongr (π i))).pmat ℂ).submatrix rel rel =
      ((Equiv.refl (Fin n)).prodCongr (π i)).pmat ℂ := by
    ext a b
    rw [Matrix.submatrix_apply, PermutationMatrix.pmat_apply', PermutationMatrix.pmat_apply',
      Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact if_congr rel.apply_eq_iff_eq rfl rfl
  refine ⟨hg.1, hg.2, ?_⟩
  rw [glPerm_val, Port.evalM_pmat, e, Equiv.pmat_prodCongr, Equiv.pmat_refl]
  rfl

/-- The p-adic receiver reads exactly the same permutation at the sampled tuple. -/
theorem FullRows.frozen_replicated_perm [HasFullValueGroup] {p : ℕ} [Fact p.Prime]
    {X : Type} [Fintype X] [DecidableEq X] (E : LocalPriceExtension p)
    (σ : L →+* ℂ_[p]) (z : J → ℂ_[p]) (rel : Fin n × X ≃ Y) (π : Equiv.Perm X) :
    let u := glPerm (Puiseux J L) (rel.permCongr ((Equiv.refl _).prodCongr π))
    ∀ (ha : AbsoluteM σ z u.val) (hi : AbsoluteM σ z u.inv),
      ScanReading.replicate n (glPerm ℂ π) = frozenUnit E σ z rel u ha hi := by
  intro u ha hi
  have hu : (1 : (Matrix Y Y (Puiseux J L))ˣ) *
      glPerm (Puiseux J L) (rel.permCongr ((Equiv.refl (Fin n)).prodCongr π)) = u := one_mul _
  have congrU : ∀ (G : (Matrix Y Y (Puiseux J L))ˣ) (h : AbsoluteM σ z G.val)
      (h' : AbsoluteM σ z G.inv), G = u →
      frozenUnit E σ z rel G h h' = frozenUnit E σ z rel u ha hi := by
    rintro G h h' rfl
    rfl
  have h1 : AbsoluteM σ z ((1 : (Matrix Y Y (Puiseux J L))ˣ) *
      glPerm (Puiseux J L) (rel.permCongr ((Equiv.refl (Fin n)).prodCongr π))).val := by
    rw [hu]
    exact ha
  have h1' : AbsoluteM σ z ((1 : (Matrix Y Y (Puiseux J L))ˣ) *
      glPerm (Puiseux J L) (rel.permCongr ((Equiv.refl (Fin n)).prodCongr π))).inv := by
    rw [hu]
    exact hi
  have key := frozenUnit_mul_perm E σ z rel 1 _ absoluteM_one absoluteM_one h1 h1'
  rw [congrU _ h1 h1' hu, frozenUnit_one, Units.val_one, Matrix.one_mul] at key
  have e : rel.trans ((rel.permCongr ((Equiv.refl (Fin n)).prodCongr π)).trans rel.symm) =
      (Equiv.refl (Fin n)).prodCongr π :=
    Equiv.ext fun x => by
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
  apply Units.ext
  rw [key, e, Equiv.pmat_prodCongr, Equiv.pmat_refl]
  rfl

end
end SectionConjecture.LogBound
