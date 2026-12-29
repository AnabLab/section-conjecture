import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleCard
import SectionConjecture.LogBound.TorusCharts.LevelMarkings

/-!
# A single frame count for both centres

Trmark 188–220 and trlist 45–63. Count over the original integral spread.
The frame covers need only be finite étale. Their pullbacks can be
disconnected. Keep the numbering by algebraic points at each embedding.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts.LevelMarkings

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open scoped TensorProduct

variable {E S Ω : Type} [CommRing E] [IsDomain E] [CommRing S] [Algebra E S]
  [Field Ω] [IsAlgClosed Ω]

/-- The count for one factor of the translated cover, as needed
in `TraceCharts.card_joint`. Only the original base is integral. -/
theorem card_factor (D : Type) [CommRing D] [Algebra E D] [Module.Finite E D]
    [Algebra.Etale E D] (u : S →+* Ω) :
    Nat.card (Sol u (S ⊗[E] D)) = Module.finrank E D := by
  let := (u.comp (algebraMap E S)).toAlgebra
  refine (Nat.card_congr Sol.tensorEquiv).trans ?_
  change Nat.card (Sol (algebraMap E Ω) D) = _
  rw [Nat.card_congr Sol.equivAlgHom]
  exact ReturnBounds.etale_card E D Ω

variable {J : Type} [Fintype J] (A : J → Type)
  [∀ j, CommRing (A j)] [∀ j, Algebra E (A j)]
  [∀ j, Module.Finite E (A j)] [∀ j, Algebra.Etale E (A j)]

theorem card_after_pullback (u : S →+* Ω) :
    Nat.card (Frames (fun j => S ⊗[E] A j) u) = ∏ j, Module.finrank E (A j) := by
  rw [Frames, Nat.card_pi]
  exact Finset.prod_congr rfl fun j _ => card_factor (E := E) (A j) u

variable [∀ j, Nontrivial (A j)]

/-- Fixed before any replica or window is chosen. -/
def degree (E : Type) [CommRing E] [IsDomain E] {J : Type} [Fintype J] (A : J → Type)
    [∀ j, CommRing (A j)] [∀ j, Algebra E (A j)]
    [∀ j, Module.Finite E (A j)] [∀ j, Algebra.Etale E (A j)] [∀ j, Nontrivial (A j)] :
    ℕ+ :=
  ⟨∏ j, Module.finrank E (A j), Finset.prod_pos fun _ _ => Module.finrank_pos⟩

/-- Use this twice, with the common and arc representatives.
In both orders `c` is definitionally `degree E A`. -/
def onPullback {Γ X : Type} (u : X → S →+* Ω) (e : Γ ≃ X) :
    MarkingOrder Γ (fun x => Frames (fun j => S ⊗[E] A j) (u x)) :=
  MarkingOrder.of_card e (degree E A) (fun x => card_after_pullback (E := E) A (u x))

/-- Changing the embedding enumerates the full fibre without
choosing a fresh order for its members (trchoice 251–255). -/
def atPlace {L : Type} [Field L] [IsAlgClosed L] (u : S →+* Ω) (v : Ω →+* L) :
    Frames (fun j => S ⊗[E] A j) u ≃ Frames (fun j => S ⊗[E] A j) (v.comp u) := by
  have size : 0 < Nat.card (Frames (fun j => S ⊗[E] A j) (v.comp u)) := by
    rw [card_after_pullback]
    exact (degree E A).pos
  have := (Nat.card_pos_iff.mp size).2
  refine Equiv.ofBijective (fun f j => (f j).map v) ?_
  apply Function.Injective.bijective_of_nat_card_le
  · intro f g h
    exact funext fun j => Sol.ext fun a => v.injective (DFunLike.congr_fun (congrFun h j) a)
  · exact ((card_after_pullback (E := E) A (v.comp u)).trans
      (card_after_pullback (E := E) A u).symm).le

end
end SectionConjecture.LogBound.TorusCharts.LevelMarkings
