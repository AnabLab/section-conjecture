import SectionConjecture.PartI.LocalPairing

/-!
# Specialization from `ℤ_p[Γ/H](1)` to `ℚ_p[Γ/H](1)`

The coefficient map `ℤ_p[Γ/H](1) → ℚ_p[Γ/H](1)` (`ratPermCLM`), which induces the specialization
of integral classes in continuous cohomology (`cohomologySpecialization`). Moved here from
`RegularPairingCore.lean` so that `GlobalImageLocal.lean` can use it.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

section RatPerm

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- `ℤ_p[Γ/H](1) → ℚ_p[Γ/H](1)`, `φ ↦ φ` with values in `ℚ_p`. -/
def ratPermCLM (H : Subgroup (Gamma ρ)) :
    twistPermRep p s χ H →SL[algebraMap ℤ_[p] ℚ_[p]] ratPermRep p s χ H where
  toFun φ x := algebraMap ℤ_[p] ℚ_[p] ((φ : Gamma ρ ⧸ H → ℤ_[p]) x)
  map_add' _ _ := funext fun _ ↦ map_add (algebraMap ℤ_[p] ℚ_[p]) _ _
  map_smul' _ _ := funext fun _ ↦ map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _
  cont := continuous_pi fun x ↦ continuous_subtype_val.comp (continuous_apply x)

/-- The values of `ratPermCLM`. -/
theorem ratPermCLM_apply (H : Subgroup (Gamma ρ)) (φ : Gamma ρ ⧸ H → ℤ_[p])
    (x : Gamma ρ ⧸ H) :
    ratPermCLM p s χ H φ x = algebraMap ℤ_[p] ℚ_[p] (φ x) :=
  rfl

/-- `ratPermCLM` is equivariant. -/
theorem ratPermCLM_equivariant (H : Subgroup (Gamma ρ)) (g : OuterPullback ρ)
    (φ : twistPermRep p s χ H) :
    ratPermCLM p s χ H ((twistPermRep p s χ H).ρ g φ) =
      (ratPermRep p s χ H).ρ g (ratPermCLM p s χ H φ) := by
  funext x
  change algebraMap ℤ_[p] ℚ_[p] (((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p]) *
      (φ : Gamma ρ ⧸ H → ℤ_[p]) ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • x)) =
    ((ratChar p χ (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) *
      algebraMap ℤ_[p] ℚ_[p] ((φ : Gamma ρ ⧸ H → ℤ_[p]) ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • x))
  rw [map_mul]
  rfl

/-- `ratPermCLM` is an open embedding: `ℤ_p` is open in `ℚ_p`. -/
theorem isOpenEmbedding_ratPermCLM (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)] :
    Topology.IsOpenEmbedding (ratPermCLM p s χ H) := by
  have h : ⇑(ratPermCLM p s χ H) = Pi.map fun _ : Gamma ρ ⧸ H ↦ ((↑) : ℤ_[p] → ℚ_[p]) := rfl
  rw [h]
  exact Topology.IsOpenEmbedding.of_isEmbedding_isOpenMap
    (Topology.IsEmbedding.piMap fun _ ↦ PadicInt.isOpenEmbedding_coe.isEmbedding)
    (IsOpenMap.piMap (fun _ ↦ PadicInt.isOpenEmbedding_coe.isOpenMap)
      (Filter.eventually_cofinite.mpr (Set.toFinite _)))

/-- A power of `p` times a `ℚ_p`-valued function on the finite set `Γ/H` is `ℤ_p`-valued. -/
theorem exists_pow_smul_mem_range_ratPermCLM (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)]
    (φ : ratPermRep p s χ H) :
    ∃ a : ℕ, (p : ℚ_[p]) ^ a • φ ∈ Set.range (ratPermCLM p s χ H) := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hb (x : Gamma ρ ⧸ H) : ∃ b : ℕ, ‖(φ : Gamma ρ ⧸ H → ℚ_[p]) x‖ ≤ (p : ℝ) ^ b := by
    obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt ‖(φ : Gamma ρ ⧸ H → ℚ_[p]) x‖ hp
    exact ⟨b, hb.le⟩
  choose b hb using hb
  let _ := Fintype.ofFinite (Gamma ρ ⧸ H)
  refine ⟨Finset.univ.sup b, ?_⟩
  have hle (x : Gamma ρ ⧸ H) :
      ‖(p : ℚ_[p]) ^ Finset.univ.sup b * (φ : Gamma ρ ⧸ H → ℚ_[p]) x‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    have hpos : (0 : ℝ) < (p : ℝ) ^ Finset.univ.sup b := pow_pos (by linarith) _
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact (hb x).trans (pow_le_pow_right₀ hp.le (Finset.le_sup (Finset.mem_univ x)))
  exact ⟨fun x ↦ ⟨_, hle x⟩, rfl⟩

end RatPerm

end SectionConjecture

end
