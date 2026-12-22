import SectionConjecture.LogBound.Kummer.Character

/-!
# Killing the Kummer class by a central scalar

This is the descent step at the end of Proposition 11.1
(`prop:kummer2`). The scalar only has to commute with the action on
torsion. The proof does not assume a commutative action on division
points.
-/

namespace SectionConjecture.LogBound.Kummer

noncomputable section

variable {Γ M : Type} [Group Γ] [AddCommGroup M]
  (ρ : Γ →* AddMonoid.End M) {P Q : M} {n s : ℕ}

/-- A lift of a central scalar at every level. It suffices to realize the
unit 1 + 2^b modulo 2^l for the level l in use. -/
def Scalars (b : ℕ) : Prop :=
  ∀ l : ℕ, ∃ u : Γ, (∀ g : Γ, InKernel ρ ((g * u)⁻¹ * (u * g))) ∧
    ∀ v : M, (2 ^ l : ℕ) • v = 0 → ρ u v - v = (2 ^ b : ℕ) • v

/-- Sah's argument in point coordinates. The correction term is a
torsion point. It produces a single division point fixed by the whole
group. -/
theorem descend {b : ℕ} (hb : Scalars ρ b) (hp : ∀ g, ρ g P = P)
    (hQ : (2 ^ n : ℕ) • Q = P) (hk : ∀ g, InKernel ρ g → ρ g Q = Q) :
    ∃ X : M, (∀ g, ρ g X = X) ∧ (2 ^ n : ℕ) • X = (2 ^ b : ℕ) • P := by
  obtain ⟨u, hu, hscalar⟩ := hb n
  have ht (g : Γ) : (2 ^ n : ℕ) • (ρ g Q - Q) = 0 := by
    rw [smul_sub, ← map_nsmul, hQ, hp, sub_self]
  refine ⟨(2 ^ b : ℕ) • Q - (ρ u Q - Q), ?_, ?_⟩
  · intro g
    have hc : ρ u (ρ g Q) = ρ g (ρ u Q) := by
      have h := congrArg (ρ (g * u)) (hk _ (hu g))
      rw [← act_mul, ← mul_assoc, mul_inv_cancel, one_mul, act_mul, act_mul ρ g] at h
      exact h
    have he := hscalar _ (ht g)
    rw [map_sub, hc, smul_sub] at he
    rw [map_sub, map_nsmul, map_sub, ← sub_add_cancel ((2 ^ b : ℕ) • ρ g Q)
      ((2 ^ b : ℕ) • Q), ← he]
    abel
  · rw [smul_sub, ht, sub_zero, smul_comm, hQ]

/-- The group of endomorphisms over the base can be considered as a
subgroup of the endomorphisms on all geometric points. -/
structure Order where
  lattice : AddSubgroup (M →+ M)
  defined : ∀ φ ∈ lattice, ∀ (g : Γ) (x : M), ρ g (φ x) = φ (ρ g x)

namespace Order

variable {ρ} (E : Order ρ)

/-- An endomorphism not divisible by 2 in the integral order. -/
def Primitive (φ : M →+ M) : Prop :=
  φ ∈ E.lattice ∧ ¬∃ ψ ∈ E.lattice, (2 : ℕ) • ψ = φ

/-- Evaluation at the generating point is injective modulo torsion. -/
def Faithful (P : M) : Prop :=
  ∀ φ ∈ E.lattice, ∀ k : ℕ, 0 < k → k • φ P = 0 → φ = 0

/-- The consequence of (11.3) (`eq:sat`) on the order of each
element of the saturation quotient. An arbitrary torsion error is
allowed on returning to the lattice. -/
def IndexBound (P : M) (d : ℕ) : Prop :=
  ∀ X : M, (∀ g, ρ g X = X) → ∀ a : ℕ, 0 < a → ∀ φ ∈ E.lattice, a • X = φ P →
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ d ∧ ∃ ψ ∈ E.lattice, ∃ k : ℕ, 0 < k ∧
      k • (D • X) = k • ψ P

end Order

end
end SectionConjecture.LogBound.Kummer
