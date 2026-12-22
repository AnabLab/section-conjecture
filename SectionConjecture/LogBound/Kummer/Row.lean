import SectionConjecture.LogBound.Kummer.Weighted
import SectionConjecture.LogBound.Kummer.IntegralLift

/-!
# The primitive endomorphism in Proposition 11.1 (`prop:kummer2`)

We work one level above the translation subgroup. Approximate the
integral operator another c+1 digits further, where c is the fixed
trace exponent of the projection. The cost is uniform even when the
level is smaller than c.
-/

open Module

namespace SectionConjecture.LogBound.Kummer.Two

noncomputable section

variable {M G Γ : Type} [AddCommGroup M] [Group G] [Group Γ]
  {ρ : Γ →* AddMonoid.End M} {σ : G →* Module.End ℤ_[2] (T M)}
  {E : Order ρ} {n r t c : ℕ}

theorem lift_to_order (hf : Full M) {U : AddSubgroup M}
    (hU : ∀ x ∈ U, (2 ^ n : ℕ) • x = 0)
    {X : Module.End ℤ_[2] (T M)}
    (hx : X ∈ Submodule.span ℤ_[2] (imageOrder E.lattice))
    (ht : LinearMap.trace ℤ_[2] (T M) X = 2 ^ c)
    (hu : ∀ w ∈ preimage U n, ∃ z : T M, (2 ^ r : ℕ) • X w = (2 ^ n : ℕ) • z) :
    ∃ ψ, E.Primitive ψ ∧ ∀ x ∈ U, (2 ^ (c + r) : ℕ) • ψ x = 0 := by
  obtain ⟨φ, hφ, Z, he⟩ := realize hx (n + (c + 1))
  have hnd (Y) : act φ ≠ (2 ^ (c + 1) : ℕ) • Y := by
    intro hy
    apply obstruction ht (Y + (2 ^ n : ℕ) • Z)
    rw [he, hy, smul_add, ← mul_smul, ← pow_add, Nat.add_comm n]
  obtain ⟨j, hj, ψ, hp, heψ⟩ := primitive_factor (E := E) hφ hnd
  refine ⟨ψ, hp, fun x h => ?_⟩
  obtain ⟨w, hw⟩ := hf n x (hU x h)
  have hw' : w ∈ preimage U n := by change level n w ∈ U; rwa [hw]
  obtain ⟨z, hz⟩ := hu w hw'
  have he' : level n (X w) = φ x := by
    rw [he, LinearMap.add_apply, LinearMap.smul_apply, map_add, level_act, hw,
      map_nsmul, pow_add, Nat.mul_comm, mul_smul, level_killed, smul_zero, add_zero]
  have he'' : (2 ^ r : ℕ) • φ x = 0 := by
    rw [← he', ← map_nsmul, hz, map_nsmul, level_killed]
  have hψ : (2 ^ r : ℕ) • (2 ^ j : ℕ) • ψ x = 0 := by
    rw [← AddMonoidHom.nsmul_apply, ← heψ]
    exact he''
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + e + r = e + (r + j) by omega, pow_add, pow_add,
    mul_smul, mul_smul, hψ, smul_zero]

variable [Module.Free ℤ_[2] (T M)] [Module.Finite ℤ_[2] (T M)]

/-- Combine (11.4) with the integral projection and the missing point
of order two. -/
theorem IntegralAverage.rows (ha : IntegralAverage σ (imageOrder E.lattice) c)
    (hi : PowerIndex σ (rep ρ) t) (hf : Full M)
    {P : M} (hp : ∀ g, ρ g P = P) :
    E.RowBound P (c + t * (3 * finrank ℤ_[2] (T M))) := by
  intro n Q hQ hd
  obtain ⟨X, htr, hx⟩ := detected_row hf hd
  obtain ⟨Y, hy, ht, hu⟩ := ha.transfer hi (preimage_deep (orbit ρ n Q) (n+1))
    (fun g w => preimage_stable hp hQ g _ w) htr hx
  refine lift_to_order hf (n := n+1) (fun x h => ?_) hy ht hu
  rw [pow_succ', mul_smul, h.1, smul_zero]

end
end SectionConjecture.LogBound.Kummer.Two
