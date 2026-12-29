import SectionConjecture.LogBound.SeedEstimates.PageMirror

/-!
# Recover the action of the issued page from its occupied seats

Trmark 298–318 and 372–378. Read the action in the order of the plan.
The extra anchor of a quotient is on the right and that of a pullback
is on the left. Neither changes the original block labelling.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.SourceRecipe

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Grid DigitWindows M5.FrameReset OrdinaryTree
open scoped Alphabet Grid

universe u
variable {Λ : Type u} {B : Type} {n : B → Type} [∀ b, DecidableEq (n b)] [∀ b, Fintype (n b)]
    {R : B → ℕ → Type} {A : Λ → PairedData} {sh : Λ → BlockShape}

/-- Extend the nominated wire actions, one per occurrence, to the whole page. -/
def action (K : Region) (A : Λ → PairedData) (a : ∀ l, (A l).W →+ (A l).W) :
    (r : SourceRecipe Λ) → (r.stdWire K A).W →+ (r.stdWire K A).W
  | leaf l => a l
  | plus r s => (r.action K A a).prodMap (s.action K A a)
  | cold r i => (r.action K A a).prodMap (.id (Band.regionWire K i).W)
  | hot i r => (AddMonoidHom.id (Band.regionWire K i).W).prodMap (r.action K A a)

/-- It suffices to check the assigned changes on the leaves in the recipe. -/
theorem action_eq (r : SourceRecipe Λ) (K : Region)
    (d : ∀ b (J : Region), R b J.len → GL (n b) ℤ_[2])
    (p : ∀ l, BlockPage n R (sh l) (A l)) (a : ∀ l, (A l).W →+ (A l).W)
    (h : ∀ l, wireChange d (p l) = a l) :
    wireChange d (r.page K p) = r.action K A a := by
  induction r with
  | leaf l => exact h l
  | plus r s hr hs => exact (wireChange_join ..).trans (congrArg₂ AddMonoidHom.prodMap
      hr hs)
  | cold r i hr => exact (wireChange_join ..).trans (congrArg₂ AddMonoidHom.prodMap
      hr (wireChange_anchor ..))
  | hot i r hr => exact (wireChange_join ..).trans (congrArg₂ AddMonoidHom.prodMap
      (wireChange_anchor ..) hr)

/-- Use the common shift of the assigned grade every time a seat occurs. -/
theorem action_seats {I : B → FI} {P : Type*} {band : P → Region} {m : Λ → FI}
    (r : SourceRecipe Λ) (seats : ∀ l, LeafSeat I R band (m l)) (π : P)
    (d : ∀ b (K : Region), R b K.len → GL (I b).α ℤ_[2]) :
    wireChange d (r.page (band π) (fun l => (seats l).page π)) =
      r.action (band π) (fun l => LeafSeat.pageWire (m l) (band π)) fun l =>
        (AddMonoidHom.id (Band.regionWire (band π) (m l)).W).prodMap
          (copP (band π) ((seats l).seatShift d π).val) := by
  exact r.action_eq _ d (fun l => (seats l).page π) _ fun l => (seats l).wireChange_page d π

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.SourceRecipe
