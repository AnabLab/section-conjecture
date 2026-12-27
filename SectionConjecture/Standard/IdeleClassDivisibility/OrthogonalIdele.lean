import SectionConjecture.Standard.IdeleClassDivisibility.KummerIdele
import SectionConjecture.Standard.IdeleClassDivisibility.LocalSymbol
import SectionConjecture.Standard.IdeleClassDivisibility.LocalNorm

/-!
# Local elements orthogonal to the field unramified outside `S`

Let `K` be a number field containing the `p`-th roots of unity, `v` a finite place and
`τ : Kˢ → K_vˢ` an embedding. `localPowers S p τ` is the group of `b ∈ K_vˣ` that are products of a
`p`-th power in `K_v` and the `p`-th power of an element of `τ(K_S)`. If `x₁ ∈ K_{v₁}ˣ` and
`x₂ ∈ K_{v₂}ˣ` are orthogonal to these groups for the Hilbert symbol, then the idèle with
components `x₁`, `x₂` and `1` elsewhere is a product of a principal idèle, a `p`-th power and a unit
outside `S` (`exists_eq_mul_pow_mul_of_orthogonal`).
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain HeightOneSpectrum NumberField IntermediateField PartI TauCeti
  TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension

variable {K : Type} [Field K] [NumberField K] (S : Finset ℕ) (p : ℕ) [hp : Fact p.Prime]
  {v : HeightOneSpectrum (𝓞 K)} (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

/-- The `b ∈ K_vˣ` of the form `τ(β)^p z^p` with `β` in the maximal extension of `K` unramified
outside `S` and `z ∈ K_vˣ`. -/
def localPowers : Subgroup (v.adicCompletion K)ˣ where
  carrier := {b | ∃ β : (SeparableClosure K)ˣ,
    (∀ g ∈ ramKernel K (SeparableClosure K) S, g (β : SeparableClosure K) = β) ∧
      ∃ z : (v.adicCompletion K)ˣ,
        algebraMap (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) b =
          τ β ^ p * algebraMap (v.adicCompletion K) _ (z : v.adicCompletion K) ^ p}
  one_mem' := ⟨1, fun g _ ↦ by simp, 1, by simp⟩
  mul_mem' := by
    rintro a b ⟨β, hβ, z, h⟩ ⟨β', hβ', z', h'⟩
    refine ⟨β * β', fun g hg ↦ by simp [hβ g hg, hβ' g hg], z * z', ?_⟩
    simp only [Units.val_mul, map_mul, h, h']
    ring
  inv_mem' := by
    rintro a ⟨β, hβ, z, h⟩
    refine ⟨β⁻¹, fun g hg ↦ by simp [hβ g hg], z⁻¹, ?_⟩
    simp only [Units.val_inv_eq_inv_val, map_inv₀, h, mul_inv, inv_pow]

omit hp in
variable {S p} in
/-- Membership in `localPowers`. -/
theorem mem_localPowers_iff (b : (v.adicCompletion K)ˣ) :
    b ∈ localPowers S p τ ↔ ∃ β : (SeparableClosure K)ˣ,
      (∀ g ∈ ramKernel K (SeparableClosure K) S, g (β : SeparableClosure K) = β) ∧
        ∃ z : (v.adicCompletion K)ˣ,
          algebraMap (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) b =
            τ β ^ p * algebraMap (v.adicCompletion K) _ (z : v.adicCompletion K) ^ p :=
  Iff.rfl

omit hp in
/-- The `p`-th powers lie in `localPowers`. -/
theorem powerSubgroup_le_localPowers :
    powerSubgroup (v.adicCompletion K)ˣ p ≤ localPowers S p τ := by
  rw [powerSubgroup_eq_range_powMonoidHom]
  rintro _ ⟨z, rfl⟩
  exact ⟨1, fun g _ ↦ by simp, z, by simp⟩

variable {p}

omit hp in
/-- The `p`-th root of unity `ζ` in the completion. -/
theorem isPrimitiveRoot_adicCompletion {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    IsPrimitiveRoot (algebraMap K (v.adicCompletion K) ζ) p :=
  hζ.map_of_injective (algebraMap K (v.adicCompletion K)).injective

/-- The prime `p` is invertible in the completion. -/
theorem isUnit_natCast_adicCompletion : IsUnit (p : v.adicCompletion K) :=
  (Nat.cast_ne_zero.2 hp.out.ne_zero).isUnit

variable {ζ : K} (hζ : IsPrimitiveRoot ζ p)

/-- `x ∈ K_vˣ` is orthogonal to `localPowers S p τ` for the Hilbert symbol. -/
def IsOrthogonal (x : (v.adicCompletion K)ˣ) : Prop :=
  ∀ b ∈ localPowers S p τ,
    (kummerCupPairing _ (isPrimitiveRoot_adicCompletion (v := v) hζ)).cup 1 1
      (kummerClass (v.adicCompletion K) isUnit_natCast_adicCompletion b)
      (kummerClass (v.adicCompletion K) isUnit_natCast_adicCompletion x) = 0

variable {S τ}

/-- An element of `K_vˣ` orthogonal to `localPowers S p τ` is a norm from every extension `K(α)`
unramified outside `S` with `α^p ∈ K`. -/
theorem IsOrthogonal.mem_range_norm {x : (v.adicCompletion K)ˣ} (hx : IsOrthogonal S τ hζ x)
    (M : IntermediateField K (SeparableClosure K)) [NumberField M] [IsAbelianGalois K M]
    (α : M) (a : Kˣ) (hα : α ^ p = algebraMap K M a) (htop : K⟮α⟯ = ⊤)
    (hM : ramKernel K (SeparableClosure K) S ≤ M.fixingSubgroup) :
    (IdeleGroup.ofAdicCompletion (𝓞 K) K v x : IdeleClassGroup (𝓞 K) K) ∈
      (ideleClassNormMap K M : IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 K) K).range := by
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 M) v
  have : w.asIdeal.LiesOver v.asIdeal := by
    rw [← hw]
    infer_instance
  rw [ofAdicCompletion_mem_range_ideleClassNormMap_iff v w]
  let b : (v.adicCompletion K)ˣ := Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a
  have hα0 : (α : SeparableClosure K) ≠ 0 := by
    intro h0
    have h1 : α = 0 := Subtype.ext h0
    rw [h1, zero_pow hp.out.ne_zero, eq_comm, map_eq_zero] at hα
    exact a.ne_zero hα
  have hb : b ∈ localPowers S p τ := by
    refine ⟨Units.mk0 α hα0, fun g hg ↦ ?_, 1, ?_⟩
    · exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hM hg) α α.2
    · have h1 : (α : SeparableClosure K) ^ p = algebraMap K _ (a : K) :=
        congrArg Subtype.val hα
      rw [Units.val_mk0, ← map_pow, h1, AlgHom.commutes, Units.val_one, map_one, one_pow, mul_one]
      exact (IsScalarTower.algebraMap_apply K (v.adicCompletion K) _ _).symm
  have h0 := (cup_kummerClass_eq_zero_comm (isPrimitiveRoot_adicCompletion hζ)
    isUnit_natCast_adicCompletion b x).1 (hx b hb)
  refine (cup_kummerClass_eq_zero_iff_mem_normGroup (isPrimitiveRoot_adicCompletion hζ)
    isUnit_natCast_adicCompletion x b (s := algebraMap M (w.adicCompletion M) α) ?_
    (adjoin_adicCompletion_eq_top v w htop)).1 h0
  rw [← map_pow, hα]
  change algebraMap M (w.adicCompletion M) (algebraMap K M a) =
    algebraMap (v.adicCompletion K) (w.adicCompletion M) (algebraMap K (v.adicCompletion K) a)
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- If `x₁` and `x₂` are orthogonal to the groups `localPowers` at `v₁` and `v₂`, the idèle with
these two components decomposes as in `exists_eq_mul_pow_mul`. -/
theorem exists_eq_mul_pow_mul_of_orthogonal {v₁ v₂ : HeightOneSpectrum (𝓞 K)}
    {τ₁ : SeparableClosure K →ₐ[K] SeparableClosure (v₁.adicCompletion K)}
    {τ₂ : SeparableClosure K →ₐ[K] SeparableClosure (v₂.adicCompletion K)}
    {x₁ : (v₁.adicCompletion K)ˣ} {x₂ : (v₂.adicCompletion K)ˣ}
    (h₁ : IsOrthogonal S τ₁ hζ x₁) (h₂ : IsOrthogonal S τ₂ hζ x₂) :
    ∃ (e : Kˣ) (z : IdeleGroup (𝓞 K) K) (u : unitsOutsideAt S K),
      IdeleGroup.ofAdicCompletion (𝓞 K) K v₁ x₁ * IdeleGroup.ofAdicCompletion (𝓞 K) K v₂ x₂ =
        IdeleGroup.unitEmbedding (𝓞 K) K e * z ^ p * u := by
  refine exists_eq_mul_pow_mul S hζ _ fun M _ _ α a hα htop hM ↦ ?_
  rw [QuotientGroup.mk_mul]
  exact mul_mem (h₁.mem_range_norm hζ M α a hα htop hM) (h₂.mem_range_norm hζ M α a hα htop hM)

end SectionConjecture.Standard
