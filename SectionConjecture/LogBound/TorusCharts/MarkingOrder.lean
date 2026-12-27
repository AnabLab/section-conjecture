import Mathlib.Data.Fintype.Prod
import Mathlib.Data.PNat.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Ordering a full fibre of markings before taking the windows

Trlist 45–63, trmark 269–273, 309–318 and Lemma 22.4 (Addendum Prop. 42).
The representatives of the lifts have already been fixed. Use the
same order of representatives for all the common tests, even if their
markings are different. Keep the full set of markings over each lift
and the same marking throughout a window block.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section
open scoped Classical

/-- The first equivalence can be prescribed by the geometry. The
second numbers the actual frame choices over each geometric point.
Neither equivalence involves a frequency window. -/
structure MarkingOrder (Γ : Type) {X : Type} (M : X → Type) where
  base : Γ ≃ X
  c : ℕ+
  frame : ∀ x, Fin c ≃ M x

namespace MarkingOrder

variable {Γ X : Type} {M : X → Type}

/-- A positive constant fibre degree suffices to number every fibre,
without a simultaneous trivialization of the cover. -/
def of_card (e : Γ ≃ X) (c : ℕ+) (h : ∀ x, Nat.card (M x) = c) : MarkingOrder Γ M where
  base := e
  c := c
  frame x := (finCongr (h x).symm).trans
    (Nat.equivFinOfCardPos (show Nat.card (M x) ≠ 0 by rw [h]; exact c.ne_zero)).symm

variable [Fintype Γ] [Nonempty Γ] (r : MarkingOrder Γ M)

/-- The number for `ProgramTerms.marks`, prior to the multiplication by P. -/
def marks : ℕ+ :=
  ⟨Fintype.card Γ * r.c, Nat.mul_pos Fintype.card_pos r.c.pos⟩

/-- Lift first, then one of the frames over it. This is the product
order of `MarkedWindows.LeafRows.index`. -/
def index : Fin r.marks ≃ Γ × Fin r.c :=
  finProdFinEquiv.symm.trans ((Fintype.equivFin Γ).symm.prodCongr (Equiv.refl _))

/-- Read the lift of a marking, in the original system of representatives. -/
def lift (i : Fin r.marks) : Γ := (r.index i).1

/-- Every actual marking appears exactly once in the list. -/
def marked : Fin r.marks ≃ Σ x, M x :=
  r.index.trans ((r.base.prodCongr (Equiv.refl _)).trans
    (Equiv.sigmaEquivProdOfEquiv fun x => (r.frame x).symm).symm)

theorem marked_apply (i : Fin r.marks) :
    r.marked i = ⟨r.base (r.lift i), r.frame (r.base (r.lift i)) (r.index i).2⟩ := rfl

/-- The two multiplicity tests in `RecoveredTables.MarkedTests` apply
before taking the product with the frequency windows. -/
theorem lift_card (a : Γ) : (Finset.univ.filter (r.lift · = a)).card = r.c := by
  calc
    _ = (({a} : Finset Γ) ×ˢ (Finset.univ : Finset (Fin r.c))).card :=
      Finset.card_equiv r.index fun i => by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and, and_true, lift]
    _ = r.c := by simp

variable (P : ℕ)

/-- The order expected by `ProductDisks.Grouped`. -/
def order : Fin ((r.marks : ℕ) * P) ≃ Fin r.marks × Fin P :=
  finProdFinEquiv.symm

/-- A labelled position gives a lift, a joint marking over it, and
a window, with no dependence of the marking on the window. -/
def enumerate : Fin ((r.marks : ℕ) * P) ≃ (Σ x, M x) × Fin P :=
  (r.order P).trans (r.marked.prodCongr (Equiv.refl _))

@[simp] theorem enumerate_order (i : Fin r.marks) (w : Fin P) :
    r.enumerate P ((r.order P).symm (i, w)) = (r.marked i, w) := by
  simp [enumerate]

/-- The actual lift read at a position. -/
theorem enumerate_base (i : Fin ((r.marks : ℕ) * P)) :
    (r.enumerate P i).1.1 = r.base (r.lift (r.order P i).1) := rfl

/-- Multiplicity after taking all windows, even for an independently
specified bijection from the physical positions. -/
theorem frequency {n : ℕ} (o : Fin n ≃ Fin r.marks × Fin P) (a : Γ) :
    (Finset.univ.filter fun i => r.lift (o i).1 = a).card = (r.c : ℕ) * P := by
  calc
    _ = ((Finset.univ.filter (r.lift · = a)) ×ˢ (Finset.univ : Finset (Fin P))).card :=
      Finset.card_equiv o fun i => by simp
    _ = _ := by rw [Finset.card_product, r.lift_card, Finset.card_fin]

/-- Collect the positions into equally sized blocks over the original
representatives. The second coordinate now includes the window. -/
def block : Fin r.marks × Fin P ≃ Γ × Fin ((r.c : ℕ) * P) :=
  (r.index.prodCongr (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
    ((Equiv.refl _).prodCongr finProdFinEquiv))

variable {Y : Type} {N : Y → Type} (s : MarkingOrder Γ N) {n Q : ℕ}

/-- Equal lengths at the same representatives imply equal block
lengths, even for different factorizations into markings and windows. -/
theorem block_eq (o : Fin n ≃ Fin r.marks × Fin P) (h : n = (s.marks : ℕ) * Q) :
    (r.c : ℕ) * P = (s.c : ℕ) * Q := by
  have he := Fintype.card_congr o
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at he
  apply Nat.mul_left_cancel (Fintype.card_pos (α := Γ))
  rw [← mul_assoc, ← mul_assoc]
  exact he.symm.trans h

/-- An order for a second common test using the same representative
at each position as the first one. Each test still ranges bijectively
over its own markings and windows. -/
def align (o : Fin n ≃ Fin r.marks × Fin P) (h : n = (s.marks : ℕ) * Q) :
    Fin n ≃ Fin s.marks × Fin Q :=
  ((o.trans (r.block P)).trans
    ((Equiv.refl Γ).prodCongr (finCongr (r.block_eq P s o h)))).trans (s.block Q).symm

/-- Pointwise common-test equality in `RecoveredTables.MarkedTests`. -/
theorem align_lift (o : Fin n ≃ Fin r.marks × Fin P) (h : n = (s.marks : ℕ) * Q)
    (i : Fin n) : s.lift (r.align P s o h i).1 = r.lift (o i).1 := by
  change (s.block Q (r.align P s o h i)).1 = (r.block P (o i)).1
  simp [align]

end MarkingOrder
end
end SectionConjecture.LogBound.TorusCharts
