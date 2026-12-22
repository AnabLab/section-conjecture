import SectionConjecture.AbelianVarieties.PowerChart

/-!
# Simultaneous logarithms of finite tuples in Proposition 7.4

The output is a logarithm for the actual point on the power. Each
coordinate recovers the specified logarithm on that factor. At every
choice of affine charts for the points, the joint field is the join
of the joint fields of the individual points.
-/

open SAV TensorProduct
open Algebra.TensorProduct (productMap)

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {A : AbVar k}
  {L : Type} [Field L] [Algebra k L] {n : ℕ}

lemma join_succ {α : Type} [CompleteLattice α] (f : Fin (n + 1) → α) :
    (⨆ i, f i) = f 0 ⊔ ⨆ i : Fin n, f i.succ := by
  refine le_antisymm (iSup_le ?_) (sup_le (le_iSup _ _) (iSup_le fun i => le_iSup f i.succ))
  intro i
  cases i using Fin.cases with
  | zero => exact le_sup_left
  | succ i => exact (le_iSup (fun j : Fin n => f j.succ) i).trans le_sup_right

theorem empty_jointField (A : AbVar k) :
    jointField ((emptyOrigin A).atZero L) (0 : (emptyOrigin A).R → L) = ⊥ := by
  refine eq_bot_iff.mpr (jointField_le.mpr ⟨fun r => ?_, fun _ => ?_⟩)
  · exact (⊥ : IntermediateField k L).algebraMap_mem ((emptyOrigin A).origin r)
  · exact (⊥ : IntermediateField k L).zero_mem

namespace OriginChart

variable {O : OriginChart A} [TopologicalSpace L] [T2Space L] [IsTopologicalRing L]

theorem HasLog.power {x : Fin n → A.Point L} {z : Fin n → O.R → L}
    (h : ∀ i, O.HasLog (x i) (z i)) :
    ∃ w : (O.power n).R → L, (O.power n).HasLog (powerPoint x) w ∧
      (∀ i : Fin n, ∀ r : O.R, w (O.coordinate n i r) = z i r) ∧
      ∀ (C : Fin n → Chart A) (u : ∀ i, (C i).R →ₐ[k] L),
        jointField (powerCoords A L n C u) w = ⨆ i, jointField (u i) (z i) := by
  induction n with
  | zero =>
    refine ⟨0, (emptyOrigin A).hasLog_zero, fun i => Fin.elim0 i, ?_⟩
    intro C u
    rw [iSup_of_empty]
    exact empty_jointField A
  | succ n ih =>
    obtain ⟨w, hw, he, hj⟩ := ih (x := fun i => x i.succ) (z := fun i => z i.succ)
      (fun i => h i.succ)
    let t := pairDeriv O (O.power n) (h 0).linear hw.linear
    refine ⟨t, (h 0).prod hw, ?_, ?_⟩
    · intro i r
      cases i using Fin.cases with
      | zero => exact (h 0).tmul_one hw r
      | succ i => exact ((h 0).one_tmul hw (O.coordinate n i r)).trans (he i r)
    · intro C u
      let C' : Fin n → Chart A := fun i => C i.succ
      let u' : ∀ i, (C' i).R →ₐ[k] L := fun i => u i.succ
      rw [join_succ]
      exact ((h 0).jointField_prod hw (u 0) (powerCoords A L n C' u')).trans
        (congrArg (jointField (u 0) (z 0) ⊔ ·) (hj C' u'))

end OriginChart
end
end SectionConjecture.AV
