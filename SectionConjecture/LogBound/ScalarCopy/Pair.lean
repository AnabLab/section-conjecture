import SectionConjecture.LogBound.ScalarCopy.Internal
import SectionConjecture.LogBound.ScalarCopy.Sublist

/-!
# Assign the product state from a single grid

Lemmas 14.3 and 17.3. Apply the grid measurement first and
then express both registers in the original group coordinates.
All tests will be made on this product.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.ScalarCopy

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open DigitWindows Shear Register

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable {f : ∀ j, B j →+ A j} {I J : FI}

variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]

open PadCalculus Availability Active
namespace Labels

variable (p : Labels f I J)
variable [M : World] [Arith M] [BandRules M]
variable [Finite (columns I).E] [Finite (columns J).E]
variable {u : ℕ → ℕ} {i : ★ ℕ} {a : ★ Arena} {c : ℕ}
variable (m : GridSystem (Active.value u i) a c) {β : ★ ℝ} (g : m.Generic β)

/-- Both points are pulled back to the actual paired coordinates. -/
def two (X : Case (columns J).E) (Y : Case ((columns I).E ⊕ (columns J).E)) :
    Two A B u i :=
  ⟨a, rig, m.toRegisterModel,
    pull (p.first i) ((measure m g).run (p.band i) Y),
    pull (p.second i) ((measure m g).run (p.band i) X)⟩

/-- The coordinate square at the selected index. -/
def Commutes (i : ★ ℕ) : Prop :=
  (p.first i).comp (twiceMap f i) =
    ((p.band i).inr (columns I) (columns J)).comp (p.second i)

variable {X : Case (columns J).E} {Y : Case ((columns I).E ⊕ (columns J).E)}
variable {v : (columns I).E ⊕ (columns J).E → ℝ}

/-- The scalar inclusion on the original labels. This implication
uses the full object on each list before any tests. -/
theorem arrow (e : p.Commutes i) (hl : Valid (Active.value u i) (p.band i))
    (hx : Markers (Active.value u i) X (v ∘ Sum.inr))
    (hy : Markers (Active.value u i) Y v)
    (gx : X.Good (Active.value u i)) (gy : Y.Good (Active.value u i)) (h : Shared X Y) :
    Arr (twiceMap f i) (p.two m g X Y).Y (p.two m g X Y).X := by
  have hs := inclusion m g hl hx hy gx gy (fun _ => rfl) h
  apply (arr_pull _ (p.first i) _ _).mpr
  rw [show (p.first i).comp (twiceMap f i) = _ from e]
  exact hs.comp (pull_arr _ _)

end Labels

end
end SectionConjecture.LogBound.ScalarCopy
