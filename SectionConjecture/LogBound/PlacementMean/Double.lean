import SectionConjecture.LogBound.PlacementMean.Expansion

/-!
# An identity letter and one involutive shear

Lemma 22.1 (`lem:compile5`), Addendum (W3)–(W4). The two
endpoints of a doubled presentation are the initial product
and its shear. Reserve a separate identity letter for clipping
the expanded expression. No change to this instruction depends
on a realization of the shear.
-/

namespace SectionConjecture.LogBound.PlacementMean

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel
open Circuit CAT

variable {R : Type*} [GateSystem R] {X : R → Type*} [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, Space (X A)] [IsometricGates X]
    {A B : R}

/-- The two endpoints of the doubling construction. -/
def two : SignalTerms.Tree Bool := .mix (.leaf false) (.leaf true) halfTime

/-- A slot and a choice of endpoint, or the clipping letter. -/
abbrev Label (n : ℕ) := Option (Slot n × Bool)

/-- The expanded tree is fixed by the depth alone. -/
def program (n : ℕ) : SignalTerms.Tree (Label n) :=
  substitute (product (tree n) two) fun i => .leaf (some i)

/-- Apply the shear only to the second endpoint. -/
def endpoint (s : A ◇ B ⇝ A ◇ B) : Bool → (A ◇ B ⇝ A ◇ B)
  | false => idG
  | true => s

/-- Gates on the entire product. The gate at `none` fixes the input. -/
def operators (s : A ◇ B ⇝ A ◇ B) (n : ℕ) : Label n → (A ◇ ampR B n ⇝ A ◇ ampR B n)
  | none => idG
  | some i => leaf (endpoint s) n i

/-- From the two-wire midpoint identity and centering of its
extra factor to the exact squared cost of removing that factor. -/
theorem doubled (s : A ◇ B ⇝ A ◇ B) (z : X (A ◇ B)) (x : X A) (o y : X B)
    (he : chord z (run s z) halfTime = x ⊠ y) (hb : Balanced o y) (n : ℕ) :
    dist ((program n).value (fun i => run (operators s n i) (pad o z n)))
      (x ⊠ amp o n) ^ 2 = dist y o ^ 2 / 2 ^ n := by
  rw [program, blocks]
  have h : two.value (fun i => run (endpoint s i) z) = x ⊠ y := by
    change chord (run idG z) (run s z) halfTime = _
    rw [run_id, he]
  exact squared o (endpoint s) z two x y h hb n

end
end SectionConjecture.LogBound.PlacementMean
