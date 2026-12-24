import SectionConjecture.LogBound.SmallSpaces.Model
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Isometries
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.BasisChange

/-!
# A common receiving component for different register names

Section 16. A relabelling at each finite level is active for
every price. Its inverse defines the inverse isometry on the
whole receiving component, even when the ranks are unbounded.
-/

namespace SectionConjecture.LogBound.SmallSpaces

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open OAI.Analysis Schanuel.ShiftedLattice
open Matrix Filter
open scoped Classical ValuedScan

open PeriodBounds Schanuel.Circuit

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {X Y : Safe C.mood}

/-- Restrict an active change and its inverse to the origin components. -/
def iso (g : Twist X Y) (h : g.Active C) : Room C X ≃ᵢ Room C Y where
  toFun := g.enter C h
  invFun := g.inv.enter C h.inv
  left_inv x := Component.ext (g.move_inv_move C x.val)
  right_inv y := Component.ext (g.move_move_inv C y.val)
  isometry_toFun := g.isometry_enter C h

variable [HasFullValueGroup] {b : ChargeScale ι}
    (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))

/-- Reindexing at the same place, with the actual charge and side. -/
def reindex (R T : Reg ι) (e : ∀ i, R i ≃ T i) :
    ValuedOriginComponent (b.envₚ s p) R ≃ᵢ ValuedOriginComponent (b.envₚ s p) T :=
  iso (C := PriceSystem.frost b .full s p)
    (Twist.perm (X := R.safe _) (Y := T.safe _) e)
    ((AdmissibleGate.perm e).active _)

/-- The change acts on the underlying shifted lattice before restriction. -/
theorem val_reindex (R T : Reg ι) (e : ∀ i, R i ≃ T i)
    (x : ValuedOriginComponent (b.envₚ s p) R) :
    (reindex s p R T e x).val =
      (Twist.perm (X := R.safe _) (Y := T.safe _) e).move
        (PriceSystem.frost b .full s p) x.val := rfl

/-- Equal register sizes suffice to place a whole sample in a single
small space. The comparisons are onto the space, so later changes can
act on points coming from any window. -/
theorem common {J : Type} [Nonempty J] (R : J → Reg ι)
    (h : ∀ j j' i, Fintype.card (R j i) = Fintype.card (R j' i)) :
    ∃ (X : Type) (_ : MetricSpace X),
      CAT.Space X ∧ Nonempty (∀ j, ValuedOriginComponent (b.envₚ s p) (R j) ≃ᵢ X) := by
  obtain ⟨a⟩ := ‹Nonempty J›
  obtain ⟨X, m, c, ⟨g⟩⟩ := model (b.envₚ s p) (R a)
  exact ⟨X, m, c, ⟨fun j =>
    (reindex s p (R j) (R a) (fun i => Fintype.equivOfCardEq (h j a i))).trans g⟩⟩

end
end SectionConjecture.LogBound.SmallSpaces
