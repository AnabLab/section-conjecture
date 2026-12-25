import SectionConjecture.Standard.CohomologyRationalization

/-!
# A line with `ℚ_p`-coefficients from a line with `ℤ_p`-coefficients

Let `G` be a compact group and `X ⊆ Y` a `G`-stable open `ℤ_p`-lattice in a continuous
`ℚ_p`-representation. If `Hⁿ(G, X) ≅ ℤ_p`, then `Hⁿ(G, Y)` is a line
(`finrank_continuousCohomology_eq_one_of_linearEquiv`), as `Hⁿ(G, Y) = Hⁿ(G, X) ⊗ ℚ_p`
(`exists_pow_smul_eq_cohomologySpecialization`,
`exists_pow_smul_eq_zero_of_cohomologySpecialization_eq_zero`).
-/

namespace SectionConjecture.Standard

open CategoryTheory TopRep SectionConjecture.PartI Topology

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {X : TopRep ℤ_[p] G} {Y : TopRep ℚ_[p] G}

/-- **`Hⁿ(G, Y)` is a line when `Hⁿ(G, X) ≅ ℤ_p`**, for a compact group `G` and a `ℤ_p`-lattice
`X ⊆ Y` (an equivariant open embedding spanning `Y` up to powers of `p`). -/
theorem finrank_continuousCohomology_eq_one_of_linearEquiv (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (hfe : IsOpenEmbedding f)
    (hfs : ∀ y, ∃ m : ℕ, ∃ x, f x = (p : ℚ_[p]) ^ m • y) (n : ℕ)
    (e : continuousCohomology n X ≃ₗ[ℤ_[p]] ℤ_[p]) :
    Module.finrank ℚ_[p] (continuousCohomology n Y) = 1 := by
  have hspan (y : Y) : ∃ a : ℕ, (p : ℚ_[p]) ^ a • y ∈ Set.range f := by
    obtain ⟨m, x, hx⟩ := hfs y
    exact ⟨m, x, hx⟩
  set s := cohomologySpecialization f hf n
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hv : s (e.symm 1) ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ :=
      exists_pow_smul_eq_zero_of_cohomologySpecialization_eq_zero f hf hfe hspan n _ h0
    have := congrArg e hm
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, map_zero] at this
    exact pow_ne_zero m (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) this
  refine (finrank_eq_one_iff_of_nonzero' _ hv).2 fun z ↦ ?_
  obtain ⟨m, x, hx⟩ := exists_pow_smul_eq_cohomologySpecialization f hf hfe hspan n z
  refine ⟨((p : ℚ_[p]) ^ m)⁻¹ * algebraMap ℤ_[p] ℚ_[p] (e x), ?_⟩
  have hx' : x = e x • e.symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  rw [mul_smul, ← LinearMap.map_smulₛₗ, ← hx', ← hx, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero m hp), one_smul]

end SectionConjecture.Standard
