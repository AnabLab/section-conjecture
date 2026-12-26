import SectionConjecture.LogBound.JointPlan.Centres.ProbePairing
import SectionConjecture.LogBound.MarkedWires.Diagonal

/-!
# The active register as a moving page and a scalar page

`Proof-ProbeGrids` §5, trmark 7–31, trrank 58–95; piece 2 of the joint family on #2098 (the
active register, `Link.e`). The relabeled product `ProbePairing.product` lives on the doubled
character register of the long and the short list. Undo the paired character relabelings and
regroup the columns, in both real copies, into

* the moving page: the columns `Z.moving` of the marked systems;
* the scalar page: `Z.duplicate`, the equations and both copies of the shared columns. The
  first copy of the shared columns and the duplicate and equation columns come from the long
  list, the second copy of the shared columns from the short list.

This happens before any restriction to the diagonal.

* `ActiveRegister.split`: the regrouping of the column labels.
* `ActiveRegister.regroup`: the transposed regrouping of the two band registers.
* `ActiveRegister.activeEquiv`: the additive identification of the doubled character register
  with the product of the moving and the scalar page (the field `e` of `Link`).
* `ActiveRegister.run_activeEquiv_product`: the relabeled product read through `activeEquiv` is
  the regrouped pair of the two band points (the tensor identity).
* `ActiveRegister.product_shift`, `ActiveRegister.run_activeEquiv_shift`: the shift commutes with
  the relabeled product and with `activeEquiv` (the shift identities).
-/

set_option autoImplicit false

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid
open scoped Alphabet OAI.NumberTheory.Transcendence.Schanuel.Circuit

namespace SectionConjecture.LogBound.JointPlan.ActiveRegister

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open ScalarCopy Shear ProbePairing MarkedWires

variable (Z : Systems)

/-- The scalar labels: the duplicate columns, the equations and both copies of the shared
columns of `Z.shape`. -/
abbrev scalar : FI :=
  FI.of (((Z.duplicate.α ⊕ Z.equations.α) ⊕ Z.shape.shared.α) ⊕ Z.shape.shared.α)

/-- **The regrouping of the column labels** (trmark 7–31): the labels of the long list
followed by the labels of the short list are the moving labels followed by the scalar labels. -/
def split :
    (Z.shape.extra.α ⊕ Z.shape.shared.α) ⊕ Z.shape.shared.α ≃ Z.moving.α ⊕ (scalar Z).α where
  toFun
    | .inl (.inl (.inl (.inl a))) => .inl a
    | .inl (.inl (.inl (.inr a))) => .inr (.inl (.inl (.inl a)))
    | .inl (.inl (.inr a)) => .inr (.inl (.inl (.inr a)))
    | .inl (.inr a) => .inr (.inl (.inr a))
    | .inr a => .inr (.inr a)
  invFun
    | .inl a => .inl (.inl (.inl (.inl a)))
    | .inr (.inl (.inl (.inl a))) => .inl (.inl (.inl (.inr a)))
    | .inr (.inl (.inl (.inr a))) => .inl (.inl (.inr a))
    | .inr (.inl (.inr a)) => .inl (.inr a)
    | .inr (.inr a) => .inr a
  left_inv := by rintro ((((_ | _) | _) | _) | _) <;> rfl
  right_inv := by rintro (_ | ((_ | _) | _) | _) <;> rfl

variable (K : Region)

/-- Two column tags side by side are one column tag on the sum of the labels. -/
def combineTag (I J : Type) : CTag I K × CTag J K ≃+ CTag (I ⊕ J) K where
  toFun x
    | (.inl a, b) => x.1 (a, b)
    | (.inr a, b) => x.2 (a, b)
  invFun y := (fun a => y (.inl a.1, a.2), fun a => y (.inr a.1, a.2))
  left_inv _ := rfl
  right_inv _ := funext fun
    | (.inl _, _) => rfl
    | (.inr _, _) => rfl
  map_add' _ _ := funext fun
    | (.inl _, _) => rfl
    | (.inr _, _) => rfl

/-- Relabel the columns of a column tag along `σ`, in both real copies. -/
def reTag {I J : Type} (σ : I ≃ J) : CTag I K ≃+ CTag J K where
  toFun x a := x (σ.symm a.1, a.2)
  invFun y a := y (σ a.1, a.2)
  left_inv x := funext fun a => by simp
  right_inv y := funext fun a => by simp
  map_add' _ _ := rfl

/-- The regrouping of the two band wires: the moving and the scalar tags are the tags of the
long and the short list. -/
def regroupW :
    ((Band.regionWire K Z.moving).prod (Band.regionWire K (scalar Z))).W ≃+
      ((Band.regionWire K (FI.of (Z.shape.extra.α ⊕ Z.shape.shared.α))).prod
        (Band.regionWire K Z.shape.shared)).W :=
  ((combineTag K Z.moving.α (scalar Z).α).trans (reTag K (split Z).symm)).trans
    (combineTag K (Z.shape.extra.α ⊕ Z.shape.shared.α) Z.shape.shared.α).symm

/-- **The transposed regrouping** of the two band registers: a pair of band points of the long
and of the short list is a pair of points of the moving and of the scalar page. -/
def regroup :
    ((Band.regionWire K (FI.of (Z.shape.extra.α ⊕ Z.shape.shared.α))).prod
        (Band.regionWire K Z.shape.shared)).X ≃+
      ((Band.regionWire K Z.moving).prod (Band.regionWire K (scalar Z))).X :=
  PairedData.trIso _ _ (regroupW Z K)

section Labels

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
  [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)] {f : ∀ j, B j →+ A j}
  (p : Labels f Z.shape.extra Z.shape.shared) (i : ℕ)

/-- **The active register** (`Link.e`; `Proof-ProbeGrids` §5, trrank 58–95): undo the paired
character relabelings of `ProbePairing.product` and regroup the columns into the moving and the
scalar page, in both real copies. -/
def activeEquiv :
    (PairedData.ofW (whole A B i)).X ≃+
      (Band.regionWire (p.region i) Z.moving).X × (Band.regionWire (p.region i) (scalar Z)).X :=
  ((back (groupEquiv A B i)).symm.trans
    ((back (firstEquiv p i)).symm.prodCongr (back (secondEquiv p i)).symm)).trans
      (regroup Z (p.region i))

/-- **The tensor identity**: the relabeled product of a band point `x` of the long list and a
band point `y` of the short list, read through `activeEquiv`, is the regrouped pair `x ⊠ y`. -/
theorem run_activeEquiv_product {c : Arena}
    (x : c (Band.regionWire (p.region i) (FI.of (Z.shape.extra.α ⊕ Z.shape.shared.α))).X)
    (y : c (Band.regionWire (p.region i) Z.shape.shared).X) :
    Schanuel.Circuit.run (activeEquiv Z p i).toEquiv (product p i x y) =
      Schanuel.Circuit.run (regroup Z (p.region i)).toEquiv (x ⊠ y) := by
  show Schanuel.Circuit.run
      ((Schanuel.Circuit.GateSystem.invG (back (groupEquiv A B i)).toEquiv ⨟
        (Schanuel.Circuit.GateSystem.invG (back (firstEquiv p i)).toEquiv ⨷
          Schanuel.Circuit.GateSystem.invG (back (secondEquiv p i)).toEquiv)) ⨟
        (regroup Z (p.region i)).toEquiv)
      (Schanuel.Circuit.run (back (groupEquiv A B i)).toEquiv
        (Schanuel.Circuit.run (back (firstEquiv p i)).toEquiv x ⊠
          Schanuel.Circuit.run (back (secondEquiv p i)).toEquiv y)) = _
  rw [Schanuel.Circuit.run_seq, Schanuel.Circuit.run_seq, Schanuel.Circuit.run_inv,
    Schanuel.Circuit.run_par, Schanuel.Circuit.run_inv, Schanuel.Circuit.run_inv]

/-- **The shift identity for the product**: shifting both band points shifts their relabeled
product. -/
theorem product_shift {c : Arena}
    (x : c (Band.regionWire (p.region i) (FI.of (Z.shape.extra.α ⊕ Z.shape.shared.α))).X)
    (y : c (Band.regionWire (p.region i) Z.shape.shared).X) (t : ℝ) :
    product p i (c.shift x t) (c.shift y t) = c.shift (product p i x y) t := by
  rw [product, product, c.run_shift, c.run_shift, ← c.shift_pack, c.run_shift]

/-- **The shift identity for the active register**: `activeEquiv` commutes with the shift. -/
theorem run_activeEquiv_shift {c : Arena} (x : c (PairedData.ofW (whole A B i)).X) (t : ℝ) :
    Schanuel.Circuit.run (activeEquiv Z p i).toEquiv (c.shift x t) =
      c.shift (Schanuel.Circuit.run (activeEquiv Z p i).toEquiv x) t :=
  c.run_shift _ x t

end Labels

end
end SectionConjecture.LogBound.JointPlan.ActiveRegister
