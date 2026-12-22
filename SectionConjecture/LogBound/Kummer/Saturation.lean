import SectionConjecture.LogBound.Kummer.Descent

/-!
# From the saturation index to divisibility

The elementwise consequence of (11.3) (`eq:sat`) suffices. Primitivity
is in the integral endomorphism order. Cancellation takes place there
using faithfulness modulo torsion.
-/

namespace SectionConjecture.LogBound.Kummer

noncomputable section

variable {Γ M : Type} [Group Γ] [AddCommGroup M]
  (ρ : Γ →* AddMonoid.End M) {P Q : M} {n s : ℕ}

namespace Order

variable {ρ} {E : Order ρ} {φ ψ : M →+ M} {b d : ℕ}

theorem Faithful.cancel (hf : E.Faithful P) (hφ : φ ∈ E.lattice) (hψ : ψ ∈ E.lattice)
    {k : ℕ} (hk : 0 < k) (he : k • φ P = k • ψ P) : φ = ψ := by
  apply sub_eq_zero.mp
  apply hf _ (E.lattice.sub_mem hφ hψ) _ hk
  rw [AddMonoidHom.sub_apply, smul_sub, he, sub_self]

/-- If a scalar multiple of a primitive element is 2^n-divisible, then
so is the scalar. -/
theorem Primitive.dvd (hφ : E.Primitive φ) (hf : E.Faithful P)
    (hψ : ψ ∈ E.lattice) {D : ℕ} (he : (2 ^ n : ℕ) • ψ = D • φ) : 2 ^ n ∣ D := by
  induction n generalizing ψ D with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul] at he
    have hd : 2 ∣ D := by
      rcases Nat.even_or_odd D with heven | ⟨r, hr⟩
      · exact even_iff_two_dvd.mp heven
      exfalso
      apply hφ.2
      refine ⟨(2 ^ n : ℕ) • ψ - r • φ,
        E.lattice.sub_mem (E.lattice.nsmul_mem hψ _) (E.lattice.nsmul_mem hφ.1 _), ?_⟩
      rw [nsmul_sub, he, hr, add_smul, mul_smul, one_smul]
      abel
    obtain ⟨e, rfl⟩ := hd
    rw [mul_smul] at he
    have he' := hf.cancel (E.lattice.nsmul_mem hψ (2 ^ n))
      (E.lattice.nsmul_mem hφ.1 e) (by decide : 0 < 2)
      (by simpa only [AddMonoidHom.nsmul_apply] using congrArg (fun f : M →+ M => f P) he)
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left 2 (ih hψ he')

/-- The exponent cost of descent is at most the scalar exponent b plus
the logarithm d of the index bound. -/
theorem IndexBound.limit (hi : E.IndexBound P d) (hf : E.Faithful P)
    (hφ : E.Primitive φ) (hX : ∀ g, ρ g Q = Q)
    (he : (2 ^ n : ℕ) • Q = (2 ^ b : ℕ) • φ P) : n ≤ d + b := by
  obtain ⟨D, hD, hle, ψ, hψ, k, hk, h⟩ :=
    hi Q hX (2 ^ n) (by positivity) _ (E.lattice.nsmul_mem hφ.1 (2 ^ b))
      (by rw [AddMonoidHom.nsmul_apply, he])
  have hc : (2 ^ n : ℕ) • ψ = (D * 2 ^ b) • φ := by
    apply hf.cancel (E.lattice.nsmul_mem hψ _) (E.lattice.nsmul_mem hφ.1 _) hk
    rw [AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply, mul_smul, ← he,
      smul_comm D, smul_comm k, ← h, smul_comm k (2 ^ n : ℕ)]
  have ha : 2 ^ n ≤ 2 ^ (d + b) := by
    rw [pow_add]
    exact (Nat.le_of_dvd (by positivity) (hφ.dvd hf hψ hc)).trans
      (Nat.mul_le_mul_right _ hle)
  exact le_of_not_gt fun hlt => (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt).not_ge ha

/-- A primitive endomorphism cannot annihilate all translations of a
sufficiently high division point. -/
theorem IndexBound.no_annihilator (hi : E.IndexBound P d) (hf : E.Faithful P)
    (hb : Scalars ρ b) (hp : ∀ g, ρ g P = P) (hn : d + b < n)
    (hQ : (2 ^ n : ℕ) • Q = P) (hφ : E.Primitive φ)
    (ha : ∀ z ∈ orbit ρ n Q, φ z = 0) : False := by
  have hq : (2 ^ n : ℕ) • φ Q = φ P := by rw [← map_nsmul, hQ]
  have hm (g : Γ) : ρ g (φ P) = φ P := by rw [E.defined _ hφ.1, hp]
  have ht (g : Γ) (hg : InKernel ρ g) : ρ g (φ Q) = φ Q := by
    rw [E.defined _ hφ.1, ← sub_eq_zero, ← map_sub]
    exact ha _ (diff_mem ρ hp hQ hg)
  obtain ⟨X, hx, he⟩ := descend ρ hb hm hq ht
  exact hn.not_ge (hi.limit hf hφ hx he)

end Order

end
end SectionConjecture.LogBound.Kummer
