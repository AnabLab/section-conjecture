import SectionConjecture.LogBound.OperandSheets.Windows
import SectionConjecture.LogBound.FullRows.Leaf

/-!
# Install the stored moving gates in the actual marked alphabet

Proof-PrescribedRows §2 and Proof-TemplateProducts §§4–6. First
descend the moving leaves and last actions over the selected field.
Then read each preparation permutation on the ports of the bank.
Prove the matrix identities for each letter and its inverse.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

variable {L K : Type} [Fintype L] [Field K] [NumberField K]

open Arith

variable {D : Design} {M : PortLayout} {e : L → ℕ+}
    {s : GrowthBudget K e} (ι : K →+* qbar)
    {Y : Type} (rel : Y ≃ M.port)
    (perm : D.I ⊕ D.J → Slot D.q × List Bool → Equiv.Perm Y)
    (U : D.I → Air L qbar M.port)

/-- Transport preparations through the specified port order. The leaf
units already use the ports of this bank. -/
def placedUnits : Placement D M L K where
  motion i := downU ι (U i)
  prep l a := rel.permCongr (perm l a)

theorem placed_motion (h : ∀ i, Stored ι s (U i)) (i : D.I) :
    s.Carries ((placedUnits (D := D) (M := M) ι rel perm U).motion i) :=
  (h i).carries

/-- Every point letter reads the corresponding descended unit
followed on the right by its own preparation. -/
theorem placed_unit (h : ∀ i, Stored ι s (U i)) (a : D.α) :
    upU ι ((placedUnits (D := D) (M := M) ι rel perm U).gates a) =
      atomGate (fun i : Address D.I D.q => U i.1 *
        glPerm (Puiseux L qbar) (rel.permCongr (perm (.inl i.1) i.2)))
        (fun j : Address D.J D.q =>
          glPerm (Puiseux L qbar) (rel.permCongr (perm (.inr j.1) j.2))) a := by
  cases a with
  | base => exact map_one _
  | ref j => exact upU_glPerm _
  | point i =>
    change upU ι (downU ι (U i.1) *
      glPerm (Puiseux L K) (rel.permCongr (perm (.inl i.1) i.2))) = _
    rw [map_mul, (h i.1).upU_downU, upU_glPerm]
    rfl

theorem placed_inv (h : ∀ i, Stored ι s (U i)) (a : D.α) :
    upU ι ((placedUnits (D := D) (M := M) ι rel perm U).gates a)⁻¹ =
      (atomGate (fun i : Address D.I D.q => U i.1 *
        glPerm (Puiseux L qbar) (rel.permCongr (perm (.inl i.1) i.2)))
        (fun j : Address D.J D.q =>
          glPerm (Puiseux L qbar) (rel.permCongr (perm (.inr j.1) j.2))) a)⁻¹ := by
  rw [map_inv, placed_unit (D := D) (M := M) ι rel perm U h]

section Bank

variable {X : Type} [Fintype X] {B : Scored.Bank X}
    (order : Y ≃ B.Leg) (moving : D.I → Air L qbar B.Leg)
    (last : Bool → Air L qbar B.Leg) (present future : Set B.Leg)
    (hd : Disjoint present future)

/-- The full row, using the same bank for the prepared leaf gates,
both last actions and both sets of fills. -/
def storedWindow : Window D B L K where
  placement := placedUnits (D := D) (M := B.W.gen.portLayout) ι order perm moving
  last b := downU ι (last b)
  present := present
  future := future
  disjoint := hd

theorem stored_paid (hm : ∀ i, Stored ι s (moving i)) (ht : ∀ b, Stored ι s (last b)) :
    (storedWindow (D := D) (B := B) ι perm order moving last present future hd).Paid s :=
  ⟨fun i => (hm i).carries, fun b => (ht b).carries⟩

theorem stored_internal (hm : ∀ i, Stored ι s (moving i)) :
    (storedWindow (D := D) (B := B) ι perm order moving last present future hd).internal.Paid s :=
  ⟨fun i => (hm i).carries, fun _ => s.carries_one⟩

theorem stored_last (ht : ∀ b, Stored ι s (last b)) (b : Bool) :
    upU ι ((storedWindow (D := D) (B := B) ι perm order moving last present future hd).last b) =
      last b :=
  (ht b).upU_downU

end Bank

end
end SectionConjecture.LogBound.OperandSheets
