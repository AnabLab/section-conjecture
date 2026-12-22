import SectionConjecture.LogBound.Kummer.Tate
import SectionConjecture.LogBound.Kummer.Homotheties
import SectionConjecture.LogBound.Kummer.IndexPower

/-!
# Restricting a Tate representation, Proposition 11.1 (`prop:kummer2`)

Only a bounded positive power in the smaller image is needed for each
element. This avoids any assumption that the smaller group is normal.
Both estimates in (11.4) use the same power bound.
-/

open Module

namespace SectionConjecture.LogBound.Kummer

noncomputable section

variable {G Γ : Type} [Group G] [Group Γ]
  {b t : ℕ} {B : Type} [Monoid B]

/-- The consequence of a bound by 2^t on the index of the two images. -/
def PowerIndex (σ : G →* B) (τ : Γ →* B) (t : ℕ) : Prop :=
  ∀ g : G, ∃ m : ℕ, 0 < m ∧ m ≤ 2 ^ t ∧ ∃ h : Γ, τ h = σ g ^ m

theorem powerIndex_of_subgroup {σ : G →* B} {τ : Γ →* B}
    (H : Subgroup G) (hpos : H.index ≠ 0) (ht : H.index ≤ 2 ^ t)
    (h : ∀ g ∈ H, ∃ u, τ u = σ g) : PowerIndex σ τ t := by
  intro g
  obtain ⟨m, hm, hm', hg⟩ := H.exists_pow_mem_of_index_ne_zero hpos g
  obtain ⟨u, hu⟩ := h _ hg
  exact ⟨m, hm, hm'.trans ht, u, hu.trans (map_pow _ _ _)⟩

open Square in
theorem PowerIndex.cost {R V : Type} [CommRing R] [Nontrivial R] [AddCommGroup V]
    [Module R V] [Module.Free R V] [Module.Finite R V]
    {σ : G →* Module.End R V} {τ : Γ →* Module.End R V}
    (hi : PowerIndex σ τ t) (U : Submodule R (Module.End R V))
    {n : ℕ} (hn : ∀ Z, Cost U n Z) (hτ : ∀ h, τ h ∈ U)
    (g : G) (hg : Near (σ g)) : Cost U (t * (3 * finrank R V)) (σ g) := by
  have hh (k : ℕ) : (σ g ^ (2 ^ t : ℕ)) ^ k ∈ U := by
    obtain ⟨m, hm, hm', u, hu⟩ := hi (g ^ k)
    obtain ⟨l, Z, he⟩ := (hg.pow k).power_difference hm hm' n
    have hf := hτ (u ^ l)
    rw [map_pow, hu, map_pow] at hf
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact (U.sub_mem_iff_right hf).mp (he.symm ▸ (hn Z : (2 ^ n : ℕ) • Z ∈ U))
  simpa using cost_dyadic hn hg t hh 1

open Two

variable {M : Type} [AddCommGroup M] {ρ : Γ →* AddMonoid.End M}

/-- Bogomolov's homothety in the fixed large image, with the scalar as
a natural number acting on the whole two-adic Tate module. -/
def Homothety {V : Type} [AddCommGroup V] [Module ℤ_[2] V]
    (σ : G →* Module.End ℤ_[2] V) (b : ℕ) : Prop :=
  2 ≤ b ∧ ∃ g, σ g = (1 + 2 ^ b : ℕ) • (1 : Module.End ℤ_[2] V)

theorem PowerIndex.scalars {σ : G →* Module.End ℤ_[2] (T M)}
    (hi : PowerIndex σ (rep ρ) t) (hf : Full M) (hb : Homothety σ b) :
    Scalars ρ (b + t) := by
  obtain ⟨hb, g, hg⟩ := hb
  obtain ⟨m, hm, hm', h, hh⟩ := hi g
  intro l
  obtain ⟨j, k, he⟩ := Units.scalar_power hb hm hm' l
  have hu : rep ρ (h ^ j) = (1 + 2 ^ (b + t) + 2 ^ l * k : ℕ) •
      (1 : Module.End ℤ_[2] (T M)) := by
    rw [map_pow, hh, hg, smul_pow, one_pow, smul_pow, one_pow, he]
  refine ⟨h ^ j, fun x => inKernel_of_one ρ hf ?_, ?_⟩
  · have eq : rep ρ (h ^ j * x) = rep ρ (x * h ^ j) := by
      rw [map_mul, map_mul, hu, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [map_mul, eq, ← map_mul, inv_mul_cancel, map_one]
  · intro v hv
    obtain ⟨z, hz⟩ := hf l v hv
    rw [← hz, ← level_rep, hu, LinearMap.smul_apply, Module.End.one_apply,
      map_nsmul, hz, add_smul, add_smul, one_smul, Nat.mul_comm _ k, mul_smul,
      hv, smul_zero, add_zero, add_sub_cancel_left]

end
end SectionConjecture.LogBound.Kummer
