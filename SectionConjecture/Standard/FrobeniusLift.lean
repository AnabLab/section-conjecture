import SectionConjecture.Foundations.CpExtensions
import SectionConjecture.Standard.PadicFrobeniusLift

/-!
# A Frobenius lift in the automorphisms of `ℂ_p` over a `p`-adic field

Draft §2, `intnorms.tex` l.433–441, uses "Frobenius acting on" the points of the special fibre
over `F̄_p`. Here it comes from an automorphism `τ` of `ℂ_p` over `k`: `τ` preserves `O_{ℂ_p}` and
induces the `q`-power Frobenius on its residue field `F̄_p`, where `F_q` is the residue field of
`k`. For a finite `L/k` inside `ℂ_p`, `τ` restricts to a generator of `Gal(L₀/k)`, where `L₀` is
the maximal unramified subextension, so `τ^{[L₀ : k]}` fixes `L₀`.

Searched Mathlib, TauCeti and openai/math for automorphisms of `ℂ_p`, Frobenius lifts and the
Galois group of unramified extensions of subfields of `ℂ_p`: Mathlib has the field `ℂ_[p]` and
its valuation; TauCeti's `unramifiedExtension` is for its `ValuativeRel` local fields, not for
subfields of `ℂ_p`. None has automorphisms of `ℂ_p`.

`τ` is the Frobenius lift `exists_padicComplex_frobeniusLift` over the image of `k`; it preserves
the norm, so it preserves `O_{ℂ_p}` and its maximal ideal. The last property holds for every
automorphism `τ` of `ℂ_p` over `k` (`algEquiv_pow_finrank_maxUnramified_apply`): `τ` maps a root
of unity in `L` to a power of it, so it maps `L₀` into itself, and the order of an automorphism of
the finite extension `L₀/k` divides `[L₀ : k]` (`algEquiv_pow_finrank_eq_one`).
-/

namespace SectionConjecture.Standard

open CpExt

section Helpers

/-- The automorphism group `G` of a finite field extension `E/F` has order dividing `[E : F]`:
its order is `[E : E^G]` (`IntermediateField.finrank_fixedField_eq_card`), and
`[E : F] = [E^G : F] [E : E^G]`. -/
theorem natCard_algEquiv_dvd_finrank (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] : Nat.card (E ≃ₐ[F] E) ∣ Module.finrank F E := by
  rw [← Subgroup.card_top, ← IntermediateField.finrank_fixedField_eq_card,
    ← Module.finrank_mul_finrank F (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E))) E]
  exact Dvd.intro_left _ rfl

/-- An automorphism `σ` of a finite field extension `E/F` satisfies `σ^{[E : F]} = 1`: its order
divides `[E : F]` (`natCard_algEquiv_dvd_finrank`). -/
theorem algEquiv_pow_finrank_eq_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (σ : E ≃ₐ[F] E) : σ ^ Module.finrank F E = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard σ).trans (natCard_algEquiv_dvd_finrank F E))

/-- Let `τ` be an automorphism of `K/F` mapping an intermediate field `E`, finite over `F`, into
itself. Then `τ^{[E : F]}` fixes `E` pointwise: `τ` restricts to an automorphism of `E/F`
(`AlgHom.bijective`), whose order divides `[E : F]` (`algEquiv_pow_finrank_eq_one`). -/
theorem algEquiv_pow_finrank_apply_of_mapsTo {F K : Type*} [Field F] [Field K] [Algebra F K]
    (τ : K ≃ₐ[F] K) (E : IntermediateField F K) [FiniteDimensional F E] (hτ : Set.MapsTo τ E E)
    {x : K} (hx : x ∈ E) : (τ ^ Module.finrank F E) x = x := by
  let τE : E →ₐ[F] E := (τ.toAlgHom.comp E.val).codRestrict E.toSubalgebra fun y => hτ y.2
  let σ : E ≃ₐ[F] E := AlgEquiv.ofBijective τE τE.bijective
  have key (n : ℕ) : (τ ^ n) x = ((σ ^ n) ⟨x, hx⟩ : K) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]; rfl
  rw [key, algEquiv_pow_finrank_eq_one, AlgEquiv.one_apply]

/-- A monoid endomorphism `f` of a domain maps a root of unity `ζ` to a power of `ζ`: `f ζ` is a
root of unity of order dividing that of `ζ` (`IsPrimitiveRoot.eq_pow_of_pow_eq_one`). -/
theorem exists_pow_eq_apply_of_pow_eq_one {R F : Type*} [CommRing R] [IsDomain R] [FunLike F R R]
    [MonoidHomClass F R R] (f : F) {ζ : R} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1) :
    ∃ i, ζ ^ i = f ζ := by
  have : NeZero (orderOf ζ) :=
    ⟨(orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hζ⟩)).ne'⟩
  obtain ⟨i, -, hi⟩ := (IsPrimitiveRoot.orderOf ζ).eq_pow_of_pow_eq_one (ξ := f ζ)
    (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  exact ⟨i, hi⟩

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- An endomorphism `τ` of `ℂ_p` over `k` maps `L₀ = k(μ_{p'} ∩ L)` into itself: it maps a root
of unity `ζ ∈ L` of order prime to `p` to a power of `ζ` (`exists_pow_eq_apply_of_pow_eq_one`),
again a root of unity in `L` of order prime to `p`. -/
theorem algHom_apply_mem_maxUnramified (τ : ℂ_[p] →ₐ[k] ℂ_[p]) (L : IntermediateField k ℂ_[p])
    {x : ℂ_[p]} (hx : x ∈ maxUnramified p k L) : τ x ∈ maxUnramified p k L := by
  suffices h : maxUnramified p k L ≤ (maxUnramified p k L).comap τ from h hx
  refine IntermediateField.adjoin_le_iff.mpr fun ζ ⟨hζL, m, hm, hmp, hζ⟩ => ?_
  obtain ⟨i, hi⟩ := exists_pow_eq_apply_of_pow_eq_one τ hm hζ
  refine IntermediateField.subset_adjoin _ _ ⟨?_, m, hm, hmp, ?_⟩
  · change τ ζ ∈ L
    rw [← hi]
    exact pow_mem hζL i
  · change τ ζ ^ m = 1
    rw [← map_pow, hζ, map_one]

/-- For every automorphism `τ` of `ℂ_p` over `k` and every finite `L/k` inside `ℂ_p`,
`τ^{[L₀ : k]}` fixes `L₀ = k(μ_{p'} ∩ L)` pointwise: `τ` maps `L₀ ⊆ L` into itself
(`algHom_apply_mem_maxUnramified`), and `L₀` is finite over `k`. -/
theorem algEquiv_pow_finrank_maxUnramified_apply (τ : ℂ_[p] ≃ₐ[k] ℂ_[p])
    (L : IntermediateField k ℂ_[p]) [FiniteDimensional k L] {x : ℂ_[p]}
    (hx : x ∈ maxUnramified p k L) : (τ ^ Module.finrank k (maxUnramified p k L)) x = x := by
  have hle : maxUnramified p k L ≤ L := IntermediateField.adjoin_le_iff.mpr Set.inter_subset_left
  have : FiniteDimensional k (maxUnramified p k L) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  exact algEquiv_pow_finrank_apply_of_mapsTo τ _
    (fun _ hy => algHom_apply_mem_maxUnramified (τ : ℂ_[p] →ₐ[k] ℂ_[p]) L hy) hx

end Helpers

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **Standard result.** (A Frobenius lift.) Let `k/ℚ_p` be finite, embedded in `ℂ_p`, with
residue field `F_q`. There is an automorphism `τ` of `ℂ_p` over `k` such that
* `τ` preserves `O_{ℂ_p}`;
* `τ` induces `x ↦ x^q` on the residue field of `O_{ℂ_p}`, for some `q > 1` (namely the order
  of the residue field of `k`);
* for every finite `L/k` inside `ℂ_p`, `τ^{[L₀ : k]}` fixes `L₀ = k(μ_{p'} ∩ L)` pointwise.

Choose `τ₀ ∈ Gal(\bar{ℚ}_p/k)` restricting to the arithmetic Frobenius of the maximal unramified
extension `k^{ur} = k(μ_{p'})`. It is an isometry, so it extends by continuity to `ℂ_p`, the
completion of `\bar{ℚ}_p`, preserves `O_{ℂ_p}`, and induces `x ↦ x^q` on the common residue field
`F̄_p`. `L₀/k` is unramified, so `Gal(L₀/k)` is cyclic of order `[L₀ : k]`, generated by the
restriction of `τ` (J.-P. Serre, *Local Fields*, Springer, 1979, Chapter III, §5; J. Neukirch,
*Algebraic Number Theory*, Springer, 1999, Chapter II, §7). -/
theorem exists_frobeniusLift :
    ∃ τ : ℂ_[p] ≃ₐ[k] ℂ_[p], (∀ x, τ x ∈ PadicComplexInt p ↔ x ∈ PadicComplexInt p) ∧
      (∃ q : ℕ, 1 < q ∧ ∀ x y : PadicComplexInt p, (y : ℂ_[p]) = τ x →
        IsLocalRing.residue _ y = IsLocalRing.residue _ x ^ q) ∧
      ∀ L : IntermediateField k ℂ_[p], FiniteDimensional k L → ∀ x ∈ maxUnramified p k L,
        (τ ^ Module.finrank k (maxUnramified p k L)) x = x := by
  let ι : k →ₐ[ℚ_[p]] ℂ_[p] := IsScalarTower.toAlgHom ℚ_[p] k ℂ_[p]
  have : FiniteDimensional ℚ_[p] ι.fieldRange :=
    (AlgHom.equivFieldRange ι).toLinearEquiv.finiteDimensional
  obtain ⟨σ, hσK, hσn, q, hq2, hq⟩ := exists_padicComplex_frobeniusLift p ι.fieldRange
  let τ : ℂ_[p] ≃ₐ[k] ℂ_[p] := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun c => hσK _ ⟨c, rfl⟩
  have hτ (x : ℂ_[p]) : τ x = σ x := rfl
  refine ⟨τ, fun x => ?_, ⟨q, hq2, fun x y hxy => ?_⟩, fun L hL x hx => ?_⟩
  · rw [mem_padicComplexInt_iff, mem_padicComplexInt_iff, hτ, hσn]
  · rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff, valuation_padicComplexInt_lt_one_iff]
    push_cast
    rw [hxy, hτ]
    exact hq _ ((mem_padicComplexInt_iff p _).mp x.2)
  · exact algEquiv_pow_finrank_maxUnramified_apply τ L hx

end SectionConjecture.Standard
