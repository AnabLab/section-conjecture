import SectionConjecture.LogBound.PathCoordinates.Marks

/-!
# Lifting cycle columns through division

Lemma 20.2 (`lem:nominated`). Lift the columns of the prescribed
short basis separately before checking that they form a basis.
-/

namespace SectionConjecture.LogBound.PathLifts

noncomputable section

open Marking PathCoordinates
variable {h n N M : ℕ} {A : Type} [AddCommGroup A]

/-- Evaluation of one finite cyclic coordinate at a torsion point. -/
def cyclic (y : A) (hy : n • y = 0) : ZMod n →+ A :=
  ZMod.lift n ⟨AddMonoidHom.mk' (fun z : ℤ => z • y) (fun a b => add_smul a b y), by
    change (n : ℤ) • y = 0
    rw [natCast_zsmul, hy]⟩

/-- Integer labels evaluate by integer multiplication. -/
theorem cyclic_cast (y : A) (hy : n • y = 0) (z : ℤ) :
    cyclic y hy z = z • y := by
  rw [cyclic, ZMod.lift_coe]
  rfl

/-- The map on the full module of records attached to a
lift of each short basis element. -/
def columns (y : Fin h → A) (hy : ∀ i, n • y i = 0) : Records h n →+ A where
  toFun v := ∑ i, cyclic (y i) (hy i) (v i)
  map_zero' := by simp
  map_add' v w := by simp [Finset.sum_add_distrib]

/-- The given columns have the prescribed reductions. -/
theorem columns_reduce
    (B : Marking.Basis h N A) (y : Fin h → A) (hy : ∀ i, n • y i = 0)
    (hs : ∀ i, M • y i = B.map (Pi.single i 1)) (v : Fin h → ℤ) :
    M • columns y hy (reduce n v) = B.map (reduce N v) := by
  change M • ∑ i, cyclic (y i) (hy i) (v i) = _
  rw [← Finset.univ_sum_single (reduce N v), map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cyclic_cast, smul_comm, hs, ← map_zsmul, ← Pi.single_smul']
  simp [reduce, zsmul_eq_mul]

end
end SectionConjecture.LogBound.PathLifts
