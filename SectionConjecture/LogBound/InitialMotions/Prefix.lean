import SectionConjecture.LogBound.ScalarGates.PureVarEval

/-!
# Initial vertices with the final stationary markings

Proof-OrdinaryRun §9.2. Move one coordinate at a time, using
the prescribed generator from the start.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InitialMotions

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel Polylogarithm
open ScalarGates TorusActions TorusCovariance

variable {S : Shape} {N : ℕ} {y : S.Q → ℂˣ} (P : Endpoint N y) (s : Finset S.Q)

/-- Set precisely the coordinates in the completed prefix to their
target values. -/
def partialValue (y : S.Q → ℂˣ) (s : Finset S.Q) (i : S.Q) : ℂˣ :=
  if i ∈ s then y i else 1

/-- Use the target generator throughout, and root one on the
unchanged identity coordinates. -/
def marking : Endpoint N (partialValue (S := S) y s) where
  ζ := P.ζ
  primitive := P.primitive
  r i := if i ∈ s then P.r i else 1
  power i := by
    by_cases hi : i ∈ s <;> simp [partialValue, hi, P.power]

/-- A pure step only replaces one root. -/
def enter (i : S.Q) : Route (s := S) N i (partialValue (S := S) y s)
    (partialValue (S := S) y (insert i s)) where
  left := marking P s
  right := marking P (insert i s)
  gen := rfl
  fixed j hj := by simp [marking, hj]

theorem enter_left {i : S.Q} (hi : i ∉ s) : (enter P s i).left.r i = 1 := by
  simp [enter, marking, hi]

theorem enter_right (i : S.Q) : (enter P s i).right.r i = P.r i := by
  simp [enter, marking]

theorem finish (i : S.Q) : (marking P Finset.univ).r i = P.r i := by
  simp [marking]

/-- Both endpoint markings in reverse chronological order. -/
def back {i : S.Q} {y' : S.Q → ℂˣ} (A : Route (s := S) N i y y') : Route N i y' y where
  left := A.right
  right := A.left
  gen := A.gen.symm
  fixed j hj := (A.fixed j hj).symm

end
end SectionConjecture.LogBound.InitialMotions
