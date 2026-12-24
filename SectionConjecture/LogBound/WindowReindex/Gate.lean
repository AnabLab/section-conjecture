import SectionConjecture.LogBound.FrequencySlots.Blocks
import SectionConjecture.LogBound.SmallSpaces.Reindex
import SectionConjecture.LogBound.ValuedAction.Builders

/-!
# Gate actions in the frequency order of a window

Section 21, before Lemma 21.5 (`lem:fixD`). Carry a change
of register names through a bounded operator on the entire
origin component.
-/

namespace SectionConjecture.LogBound.WindowReindex

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open OAI.Analysis Schanuel.ShiftedLattice
open Matrix Filter
open scoped Classical ValuedScan
open PeriodBounds Schanuel.Circuit SmallSpaces

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {R T : Reg ι}

local notation "W" => b.envₚ s p

/-- Conjugating the entry matrix is enough to intertwine the
gates even when the underlying register types differ. -/
theorem move (e : ∀ i, R i ≃ T i) (D : ValuedAction.Gate W R) (G : ValuedAction.Gate W T)
    (he : ∀ᶠ i in b.U, ∀ x y, D.mat i x y = G.mat i (e i x) (e i y))
    (z : ValuedOriginComponent W R) :
    reindex s p R T e (D.act z) = G.act (reindex s p R T e z) := by
  apply Component.ext
  rw [val_reindex, ValuedAction.Gate.value, ValuedAction.Gate.value, val_reindex]
  unfold Twist.move
  dsimp only [AmbientLattice.rescale, AmbientLattice.push, PriceSystem.split, ValuedScale.split]
  erw [ValuedLattice.rescale_push, ValuedLattice.push_push, ValuedLattice.push_push]
  apply ValuedLattice.push_congr
  filter_upwards [he] with i hi
  change (e i).pmat ℂ * D.mat i = G.mat i * (e i).pmat ℂ
  rw [Equiv.pmat_mul, Equiv.mul_pmat]
  ext x y
  simpa using hi ((e i).symm x) y

open scoped Kronecker

/-- The matrix on the larger register may have its frequency slot in
the middle. After reindexing, the gate acts on the active register
without any restriction on the input point. -/
theorem passive (F : Reg ι) (e : ∀ i, R i ≃ F i × T i)
    (D : ValuedAction.Gate W R) (G : ValuedAction.Gate W T)
    (he : ∀ᶠ i in b.U, FrequencySlots.Blocks (e i) (D.mat i) (G.mat i))
    (z : ValuedOriginComponent W R) :
    reindex s p R (F.prod T) e (D.act z) =
      (G.passive F).act (reindex s p R (F.prod T) e z) := by
  apply move
  filter_upwards [he] with i hi x y
  rw [ValuedAction.Gate.passive_mat]
  have h := hi (e i x).1 (e i y).1 (e i x).2 (e i y).2
  simp only [Prod.mk.eta, Equiv.symm_apply_apply] at h
  rw [h, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]

end
end SectionConjecture.LogBound.WindowReindex
