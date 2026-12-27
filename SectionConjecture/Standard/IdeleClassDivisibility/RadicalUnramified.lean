import SectionConjecture.Standard.IdeleClassDivisibility.KummerIdele
import SectionConjecture.Ported.TauCeti.NumberField.Kummer.Unramified
import SectionConjecture.Ported.TauCeti.FieldTheory.KummerCyclic

/-!
# Radical extensions unramified outside `S`

Let `K` be a number field containing the `p`-th roots of unity and `S` a finite set of primes
containing `p`. If the valuation of `e ∈ Kˣ` at every place outside `S` is divisible by `p`, then
the `p`-th roots of `e` are fixed by the inertia groups outside `S`
(`ramKernel_le_fixingSubgroup_adjoin`).
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain HeightOneSpectrum NumberField IntermediateField PartI TauCeti
  TauCeti.NumberField TauCeti.GlobalNumberFields

variable {K : Type} [Field K] [NumberField K] (S : Finset ℕ) {p : ℕ} [hp : Fact p.Prime]
  {ζ : K} (hζ : IsPrimitiveRoot ζ p)

/-- The generator of a simple extension generates it. -/
theorem adjoin_adjoinSimple_gen_eq_top {F E : Type} [Field F] [Field E] [Algebra F E] (α : E) :
    F⟮AdjoinSimple.gen F α⟯ = ⊤ :=
  IntermediateField.lift_injective _ (by simp)

/-- The `n`-th powers have finite relative index in every cyclic subgroup. -/
theorem isFiniteRelIndex_zpowers {G : Type} [CommGroup G] (n : ℕ) [NeZero n] (x : G) :
    (powMonoidHom n : G →* G).range.IsFiniteRelIndex (Subgroup.zpowers x) := by
  let Q := Subgroup.zpowers x ⧸ (powMonoidHom n : G →* G).range.subgroupOf (Subgroup.zpowers x)
  have hfg' : Group.FG (Subgroup.zpowers x) := (Group.fg_iff_subgroup_fg _).2
    ⟨{x}, by rw [Finset.coe_singleton, Subgroup.zpowers_eq_closure]⟩
  have hfg : Group.FG Q := QuotientGroup.fg _
  have ht : IsMulTorsion Q := fun q ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨y, rfl⟩
  have : Finite Q := CommGroup.finite_of_fg_isMulTorsion Q ht
  exact ⟨Nat.card_pos.ne'⟩

include hζ in
omit [NumberField K] in
/-- A radical extension of exponent `p` is Galois if the base contains the `p`-th roots of unity. -/
theorem isGalois_adjoin_of_pow_eq {ε : SeparableClosure K} {e : K}
    (hε : ε ^ p = algebraMap K _ e) : IsGalois K K⟮ε⟯ :=
  isGalois_of_pow_eq_of_adjoin_eq_top hζ (s := AdjoinSimple.gen K ε) (b := e)
    (Subtype.ext hε) (adjoin_adjoinSimple_gen_eq_top ε)

include hζ in
/-- A `p`-th root of an element whose valuations outside `S ∋ p` are divisible by `p` generates an
extension fixed by the inertia groups outside `S`. -/
theorem ramKernel_le_fixingSubgroup_adjoin (hpS : p ∈ S) {ε : SeparableClosure K} {e : Kˣ}
    (hε : ε ^ p = algebraMap K _ (e : K))
    (he : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ placesAboveS K S →
      ∃ c : Kˣ, v.valuation K ((e * c ^ p : Kˣ) : K) = 1) :
    ramKernel K (SeparableClosure K) S ≤ K⟮ε⟯.fixingSubgroup := by
  have hG : IsGalois K K⟮ε⟯ := isGalois_adjoin_of_pow_eq hζ hε
  have : FiniteDimensional K K⟮ε⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : NumberField K⟮ε⟯ := NumberField.of_module_finite K _
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hroots : HasEnoughRootsOfUnity K p := ⟨⟨ζ, hζ⟩, inferInstance⟩
  refine ramKernel_le_of_inertiaOutside_subset S
    (inertiaOutside_subset_fixingSubgroup S K K⟮ε⟯ (fun σ _ x ↦ σ.commutes x) fun Q hQ ↦ ?_)
  have hv : Q.under (𝓞 K) ∉ placesAboveS K S := fun hmem ↦ by
    obtain ⟨q, hq, hqQ⟩ := Ideal.IsPrime.prod_mem_iff.mp
      (show (∏ q ∈ S.filter Nat.Prime, (q : 𝓞 K)) ∈ (Q.under (𝓞 K)).asIdeal from hmem)
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under, Ideal.mem_comap, map_natCast] at hqQ
    exact hQ q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2 hqQ
  have hpv : (p : 𝓞 K) ∉ (Q.under (𝓞 K)).asIdeal := fun h ↦
    hv (Ideal.prod_mem _ (Finset.mem_filter.2 ⟨hpS, hp.out⟩) h)
  obtain ⟨c, hc⟩ := he _ hv
  let Δ : Subgroup Kˣ := Subgroup.zpowers (e * c ^ p)
  have hΔ : ∀ a ∈ Δ, (Q.under (𝓞 K)).valuation K (a : K) = 1 := by
    rintro _ ⟨n, rfl⟩
    simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, hc, one_zpow]
  have := isFiniteRelIndex_zpowers p (e * c ^ p)
  let M := kummerField (SeparableClosure K) p Δ
  have hNM : NumberField M := inferInstanceAs (NumberField (kummerField (SeparableClosure K) p Δ))
  have hle : K⟮ε⟯ ≤ M := by
    rw [adjoin_simple_le_iff]
    have h1 : ε * algebraMap K _ (c : K) ∈ M := by
      refine mem_kummerField_of_pow_eq (Subgroup.mem_zpowers (e * c ^ p)) ?_
      rw [mul_pow, hε, ← map_pow, ← map_mul]
      simp
    have h2 : ε = ε * algebraMap K _ (c : K) * algebraMap K _ ((c⁻¹ : Kˣ) : K) := by
      rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    rw [h2]
    exact mul_mem h1 (M.algebraMap_mem _)
  let _ : Algebra K⟮ε⟯ M := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower K K⟮ε⟯ M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := isScalarTower_ringOfIntegers (F := K) (M := K⟮ε⟯) (E := M)
  have hM := isUnramifiedIn_kummerField_of_valuation_eq_one (E := SeparableClosure K) (Δ := Δ)
    hpv hΔ
  obtain ⟨P, _, _⟩ := (inferInstance : Nonempty (Q.asIdeal.primesOver (𝓞 M)))
  have hPQ : P.LiesOver Q.asIdeal := inferInstance
  have hPv : P.LiesOver (Q.under (𝓞 K)).asIdeal := .trans P Q.asIdeal _
  have : Algebra.IsUnramifiedAt (𝓞 K) P := hM P inferInstance hPv
  exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) Q.asIdeal P

end SectionConjecture.Standard
