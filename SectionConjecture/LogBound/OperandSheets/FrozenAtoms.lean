import SectionConjecture.LogBound.FullRows.LeafBounds
import SectionConjecture.LogBound.OperandLetters.Copies
import SectionConjecture.LogBound.OperandSheets.Placement

/-!
# Copy the frozen leaf gates onto the issued alphabet

Trmean 190–205 and Proof-InternalSpecialization §1. Use the same
set of successful samples for all placement addresses. At H take the
gates from the common calculation, including when pricing the matched
arc. The two series rings and the two port enumerations may differ.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open Matrix OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Pairing
open PlacementMean FullRows OperandLetters ValuedAction
open scoped Classical

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {ι : Type}
    {W : ValuedEnvironment ι} {R : Reg ι} {D : Design}
    {M : ι → PortLayout} {J K : ι → Type}
    [∀ k, Fintype (J k)] [∀ k, Field (K k)] [∀ k, NumberField (K k)]
    (A : ∀ k, Placement D (M k) (J k) (K k))
    (σ : ∀ k, K k →+* ℂ_[p]) (y : ∀ k, J k → ℂ_[p]) (r : ∀ k, R k ≃ (M k).port)
    (good : ι → Prop)
    (hG : ∀ k, good k → ∀ a, AbsoluteM (σ k) (y k) ((A k).gates a).val)
    (hG' : ∀ k, good k → ∀ a, AbsoluteM (σ k) (y k) ((A k).gates a).inv)

/-- The leaf calculation of a varying sequence of original placements. -/
def placedLeaves : Leaves (p := p) R D.α where
  K := K
  J := J
  P := fun k => (M k).port
  σ := σ
  y := y
  rel := r
  G := fun k => (A k).gates
  good := good
  conv := hG
  conv' := hG'

variable (C : Leaves (p := p) R D.α) (E : ι → LocalPriceExtension p)
    (hC : C.Bounded (W := W) E) (t : D.I ⊕ D.J → Gate W R)

/-- The unused address of each leaf carries its own gate. Occupied
addresses use the frozen unit of the corresponding placed letter. -/
def placedInstructions : (D.I ⊕ D.J) × Option (Slot D.q × List Bool) → Gate W R
  | (l, none) => t l
  | (l, some v) => C.gates E hC .base (letter (l, some v))

/-- The code of the issued program uses precisely the common gates,
including the clipping letter. -/
theorem copies_instructions :
    D.copies (Gate.identity W R) (placedInstructions C E hC t) = C.gates E hC .base := by
  funext a
  match a with
  | .base => exact (C.gates_clip E hC .base).symm
  | .point (_, _) => rfl
  | .ref (_, _) => rfl


variable {C E} (matchC : (placedLeaves (R := R) (D := D) A σ y r good hG hG').Matched C E)

theorem placedLeaves_unit (k : ι) (hk : good k) (a : D.α) :
    (placedLeaves (R := R) (D := D) A σ y r good hG hG').unit E k hk a =
      frozenUnit (E k) (σ k) (y k) (r k) ((A k).gates a) (hG k hk a) (hG' k hk a) := rfl

private theorem copyMatrix (B : Leaves (p := p) R D.α) (H : B.Matched C E)
    {k : ι} (hk : B.good k) (h₀ : B.G k .base = 1) (a : D.α) :
    ((D.copies (Gate.identity W R) (placedInstructions C E hC t)) a).matrix k =
      B.unit E k hk a := by
  rw [copies_instructions]
  exact H.gates_matrix (W := W) (k := k) hC .base hk h₀ a

include matchC in
/-- At a good index, simultaneously for the entire alphabet, the
matrices are those of the paired calculation at its own tuple. -/
theorem copies_frozen {k : ι} (hk : good k) (a : D.α) :
    ((D.copies (Gate.identity W R) (placedInstructions C E hC t)) a).matrix k =
      frozenUnit (E k) (σ k) (y k) (r k) ((A k).gates a) (hG k hk a) (hG' k hk a) := by
  have hclip : (A k).gates .base = 1 := rfl
  exact (copyMatrix (W := W) (D := D) (C := C) (E := E) hC t
    (placedLeaves (R := R) (D := D) A σ y r good hG hG') matchC (k := k) hk hclip a).trans
    (placedLeaves_unit (R := R) A σ y r good hG hG' (E := E) k hk a)

include matchC in
/-- The same instruction realizes the moving unit followed by its
preparation, the atom identity used in the receiver cost. -/
theorem instructions_frozen {k : ι} (hk : good k) (l : D.I ⊕ D.J)
    (v : Slot D.q × List Bool) :
    ∃ h h', (placedInstructions C E hC t (l, some v)).matrix k =
      frozenUnit (E k) (σ k) (y k) (r k)
        ((A k).leaf l * glPerm (Puiseux (J k) (K k)) ((A k).prep l v)) h h' := by
  rw [← (A k).placed]
  refine ⟨hG k hk _, hG' k hk _, ?_⟩
  have e := copies_frozen (W := W) (R := R) (D := D) (C := C) (E := E) A σ y r good hG hG'
    hC t matchC hk (letter (l, some v))
  cases l <;> exact e

end
end SectionConjecture.LogBound.OperandSheets
