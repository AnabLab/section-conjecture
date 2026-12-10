import Example.Statement

/-!
# Proofs, and how far they have got

A target has a proof once this file has a theorem whose type is exactly the
target, followed by status lines. Lean checks the status lines on every build:
if they stop being true, the build fails. `AGENTS.md` lists the forms they take.

`ProductClaim` has no theorem here: no proof of it is recorded.
-/

namespace Example

/-- `SumClaim` holds. -/
theorem sumClaim : SumClaim := by
  intro m n hm hn
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hn
  exact ⟨a + b, (Nat.mul_add 2 a b).symm⟩

end Example

-- Status of `sumClaim`. Lean compares the comment below with what it finds.
/-- info: 'Example.sumClaim' does not depend on any axioms -/
#guard_msgs in
#print axioms Example.sumClaim
