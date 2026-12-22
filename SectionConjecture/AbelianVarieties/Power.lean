import SectionConjecture.AbelianVarieties.ProductField
import TauCeti.AlgebraicGeometry.AbelianVariety.Trivial

/-!
# Finite powers and tuples of points

The empty power in Proposition 7.4 is the trivial abelian variety,
including when the Mordell–Weil tuple is empty.
-/

open SAV
open TauCeti.AlgebraicGeometry.AbelianVariety (trivial isTerminalTrivialToOver)

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {A : AbVar k}
  {L : Type} [Field L] [Algebra k L] {n : ℕ}

/-- Right-associated product with the trivial group as empty power. -/
def _root_.SAV.AbVar.power (A : AbVar k) : ℕ → AbVar k
  | 0 => ofTC (trivial k)
  | n + 1 => A.prod (A.power n)

instance powerZero_subsingleton : Subsingleton ((A.power 0).Point L) where
  allEq a b := congrArg Additive.ofMul ((isTerminalTrivialToOver k).hom_ext
    (Additive.toMul a) (Additive.toMul b))

private def splitSucc (M : Type) [AddCommGroup M] (n : ℕ) :
    (Fin (n + 1) → M) ≃+ M × (Fin n → M) where
  toEquiv := (Fin.consEquiv (fun _ : Fin (n + 1) => M)).symm
  map_add' _ _ := rfl

/-- A tuple of points is canonically a point of the power. -/
def powerEquiv (A : AbVar k) (L : Type) [Field L] [Algebra k L] :
    (n : ℕ) → (Fin n → A.Point L) ≃+ (A.power n).Point L
  | 0 => {
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _ }
  | n + 1 =>
    (splitSucc (A.Point L) n).trans
      (((AddEquiv.refl (A.Point L)).prodCongr (powerEquiv A L n)).trans
        (prodEquiv A (A.power n) L).symm)

def powerPoint (x : Fin n → A.Point L) : (A.power n).Point L := powerEquiv A L n x

@[simp] lemma powerPoint_empty (x : Fin 0 → A.Point L) : powerPoint x = 0 := rfl

lemma powerPoint_succ (x : Fin (n + 1) → A.Point L) :
    powerPoint x = prodPoint (x 0) (powerPoint (fun i : Fin n => x i.succ)) := rfl

@[simp] lemma powerPoint_zero : powerPoint (0 : Fin n → A.Point L) = 0 :=
  (powerEquiv A L n).map_zero

lemma powerPoint_add (x y : Fin n → A.Point L) :
    powerPoint (fun i => x i + y i) = powerPoint x + powerPoint y :=
  (powerEquiv A L n).map_add x y

lemma powerPoint_smul (x : Fin n → A.Point L) (d : ℕ) :
    powerPoint (fun i => d • x i) = d • powerPoint x :=
  map_nsmul (powerEquiv A L n) d x

@[simp] lemma map_powerPoint {M : Type} [Field M] [Algebra k M] (e : L →ₐ[k] M)
    (x : Fin n → A.Point L) :
    (A.power n).map e (powerPoint x) = powerPoint (fun i => A.map e (x i)) := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    change (A.prod (A.power n)).map e (prodPoint (x 0) (powerPoint (fun i : Fin n => x i.succ))) =
      prodPoint (A.map e (x 0)) (powerPoint (fun i : Fin n => A.map e (x i.succ)))
    rw [map_prodPoint, ih]

/-- The chart used at the empty tuple. -/
def emptyOrigin (A : AbVar k) : OriginChart (A.power 0) :=
  Classical.choice (originChart_nonempty _)

/-- Affine chart at a power point. A different chart may be chosen
at each coordinate. -/
def powerChart (A : AbVar k) : (n : ℕ) → (Fin n → Chart A) → Chart (A.power n)
  | 0, _ => (emptyOrigin A).toChart
  | n + 1, C => (C 0).prod (powerChart A n (fun i => C i.succ))

def OriginChart.power (O : OriginChart A) : (n : ℕ) → OriginChart (A.power n)
  | 0 => emptyOrigin A
  | n + 1 => O.prod (O.power n)

end
end SectionConjecture.AV
