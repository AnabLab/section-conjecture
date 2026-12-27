import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
import SectionConjecture.LogBound.MarkedWindows.TemplateProducts
import SectionConjecture.LogBound.LeafGates.Input

/-!
# Port permutations before the moving gates

Trmean 37–109, W1 of the addendum. Use only permutations for
the changes of register, including reassociations and padding.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafTemplates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation
open HodgeBounds TapTemplates ValuedProducts
open AdmissibleGate AdmissibleGate.PermTrace
open scoped Alphabet

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι}
    {X Y Z : Safe C.mood}

variable {x : Hall C X} {y : Hall C Y} {z : Hall C Z}

/-- Change of row coordinates, without any change in the point. -/
def Exchange (x : Hall C X) (y : Hall C Y) : Prop :=
  ∃ e : ∀ i, X i ≃ Y i, run (AdmissibleGate.perm e) x = y

theorem Exchange.refl (x : Hall C X) : Exchange x x :=
  ⟨fun _ => Equiv.refl _, by rw [← perm_idG, run_id]⟩

theorem Exchange.symm (h : Exchange x y) : Exchange y x := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨fun i => (e i).symm, run_inv (AdmissibleGate.perm e) x⟩

theorem Exchange.trans (h : Exchange x y) (k : Exchange y z) : Exchange x z := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨f, rfl⟩ := k
  refine ⟨fun i => (e i).trans (f i), ?_⟩
  rw [← run_seq, perm_seq]

theorem Exchange.prod {W : Safe C.mood} {w : Hall C W}
    (h : Exchange x y) (k : Exchange z w) : Exchange (x ⊠ z) (y ⊠ w) := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨f, rfl⟩ := k
  refine ⟨fun i => (e i).prodCongr (f i), ?_⟩
  rw [← run_par, perm_par]

theorem Exchange.assoc (x : Hall C X) (y : Hall C Y) (z : Hall C Z) :
    Exchange ((x ⊠ y) ⊠ z) (x ⊠ (y ⊠ z)) :=
  ⟨fun _ => Equiv.prodAssoc _ _ _, run_assoc ..⟩

theorem Exchange.unassoc (x : Hall C X) (y : Hall C Y) (z : Hall C Z) :
    Exchange (x ⊠ (y ⊠ z)) ((x ⊠ y) ⊠ z) :=
  ⟨fun _ => (Equiv.prodAssoc _ _ _).symm, run_inv_assoc ..⟩

theorem Exchange.swap (x : Hall C X) (y : Hall C Y) : Exchange (x ⊠ y) (y ⊠ x) :=
  ⟨fun _ => Equiv.prodComm _ _, run_swap ..⟩

theorem Exchange.right (x : Hall C X) : Exchange (x ⊠ hallO C unitR) x :=
  ⟨fun _ => Equiv.prodPUnit _, run_right x⟩

end
end SectionConjecture.LogBound.LeafTemplates
