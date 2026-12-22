import SectionConjecture.AbelianVarieties.Power

/-!
# Affine coordinates on finite powers
-/

open SAV TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {A : AbVar k}
  {L : Type} [Field L] [Algebra k L] {n : ℕ}

/-- Coordinates of a power point in the product of the chosen charts. -/
def powerCoords (A : AbVar k) (L : Type) [Field L] [Algebra k L] :
    (n : ℕ) → (C : Fin n → Chart A) → (∀ i, (C i).R →ₐ[k] L) →
      ((powerChart A n C).R →ₐ[k] L)
  | 0, _, _ => (emptyOrigin A).atZero L
  | n + 1, C, u =>
    productMap (u 0) (powerCoords A L n (fun i => C i.succ) (fun i => u i.succ))

theorem powerCoords_point (C : Fin n → Chart A) (u : ∀ i, (C i).R →ₐ[k] L) :
    (powerChart A n C).point (powerCoords A L n C u) =
      powerPoint (fun i => (C i).point (u i)) := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let C' : Fin n → Chart A := fun i => C i.succ
    let u' : ∀ i, (C' i).R →ₐ[k] L := fun i => u i.succ
    exact (Chart.prod_point (C 0) (powerChart A n C') (u 0) (powerCoords A L n C' u')).trans
      (congrArg (prodPoint ((C 0).point (u 0))) (ih C' u'))

/-- The regular function on the product depending only on the i-th
factor. -/
def OriginChart.coordinate (O : OriginChart A) :
    (n : ℕ) → Fin n → (O.R →ₐ[k] (O.power n).R)
  | 0, i => Fin.elim0 i
  | n + 1, i =>
    Fin.cases (includeLeft : O.R →ₐ[k] O.R ⊗[k] (O.power n).R)
      (fun j => includeRight.comp (O.coordinate n j)) i

lemma OriginChart.coordinate_zero (O : OriginChart A) (r : O.R) :
    O.coordinate (n + 1) 0 r = r ⊗ₜ[k] (1 : (O.power n).R) := rfl

lemma OriginChart.coordinate_succ (O : OriginChart A) (i : Fin n) (r : O.R) :
    O.coordinate (n + 1) i.succ r = (1 : O.R) ⊗ₜ[k] O.coordinate n i r := rfl

end
end SectionConjecture.AV
