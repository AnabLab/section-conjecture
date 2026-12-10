/-!
# The statements

What the project aims to prove, in Lean. `STATEMENT.md` says the same in words.

Each target is a proposition. Stating it here claims nothing: it is neither
assumed nor proved. Proofs are recorded in `Example/Proof.lean`.
-/

namespace Example

/-- A natural number is even when it is twice some natural number. -/
def IsEven (n : Nat) : Prop :=
  ∃ k : Nat, n = 2 * k

/-- The sum of two even natural numbers is even. -/
def SumClaim : Prop :=
  ∀ m n : Nat, IsEven m → IsEven n → IsEven (m + n)

/-- The product of an even natural number with any natural number is even. -/
def ProductClaim : Prop :=
  ∀ m n : Nat, IsEven m → IsEven (m * n)

end Example
