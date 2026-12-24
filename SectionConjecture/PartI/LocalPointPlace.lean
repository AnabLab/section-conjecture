import SectionConjecture.Curves.Pi1
import SectionConjecture.PartI.LocalPointLift
import SectionConjecture.Standard.GenericLocalPoint

/-!
# The place of `Ω` at a local point of the generic point

For `exists_mem_specialInertia_conj_mem_coverSubgroup` (draft §5, splitglobal.tex l.15–17, "`s_p`
is the pro-`p` abelian section of a local point", and l.106–107). The section of a point of a
curve over the completion `K_w` is realized by the decomposition group of a place of `Ω`. At the
generic point the point is a `K`-embedding `ι : E → K_w` of a function field `F ⊆ E ⊆ Ω`, and
the place `v` of `Ω` extends the valuation ring `ι⁻¹(O_w)` of `E`.

* `exists_valuationSubring_comap_eq_of_algHom`: such a `v` exists over any given place `W` of
  `K̄` over `w`, if `K` is algebraically closed in `E`.
* `apply_eq_of_mem_decompositionSubgroup`: the decomposition group of `v` over `F` fixes `E`.
* `exists_mem_inertiaSubgroup_res_eq`: its inertia group over `F` maps onto that of `W`. This is
  proved in `PartI/LocalPointLift.lean` by realizing `v` through an embedding `Ω → ℚ̄_p`.

Mathlib has Chevalley's extension theorem (`LocalSubring.exists_le_valuationSubring`) and the
transitivity of the Galois action on the primes over a prime in a finite Galois extension
(`Mathlib.NumberTheory.RamificationInertia.Galois`), but nothing on the infinite extensions
`K̄/K` and `Ω/F` used here, or on henselizations.
-/

noncomputable section

namespace SectionConjecture

open IsDedekindDomain NumberField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **The place of `Ω` over a `K_w`-point and over `W`** (draft §5, splitglobal.tex l.15–17). Let
`F ⊆ E ⊆ Ω` with `K` algebraically closed in `E`, `ι : E → K_w` a `K`-embedding and `W` a place
of `K̄` over `w`. Some valuation subring `v` of `Ω` restricts to `W` on `K̄` and to
`ι⁻¹(O_w)` on `E`.

Chevalley's extension theorem (`LocalSubring.exists_le_valuationSubring`) gives a valuation
subring `v'` of `Ω` with `v' ∩ E = ι⁻¹(O_w)`. Then `v' ∩ K̄` and `W` lie over the same valuation
ring `(𝓞 K)_w = O_w ∩ K` of `K`, so `W = g(v' ∩ K̄)` for some `g ∈ G_K`, by the conjugation
theorem for the normal extension `K̄/K` (A. J. Engler and A. Prestel, *Valued fields*, Springer,
2005, Theorem 3.2.15). As `K` is algebraically closed in
`E`, restriction `Gal(Ω/E) → G_K` is onto, and `v = σ v'` for a lift `σ` of `g` works. -/
theorem exists_valuationSubring_comap_eq_of_algHom [NumberField K]
    (E : IntermediateField F (Ω F)) (hE : ∀ x : E, IsAlgebraic K x → x ∈ (algebraMap K E).range)
    (w : HeightOneSpectrum (𝓞 K)) (ι : E →ₐ[K] w.adicCompletion K)
    (W : ValuationSubring (Kbar K F))
    (hwW : ∀ r : 𝓞 K, r ∈ w.asIdeal ↔ algebraMap K (Kbar K F) (r : K) ∈ W.nonunits) :
    ∃ v : ValuationSubring (Ω F), v.comap (algebraMap (Kbar K F) (Ω F)) = W ∧
      v.comap (algebraMap E (Ω F)) =
        (w.adicCompletionIntegers K).comap (ι : E →+* w.adicCompletion K) := by
  sorry

/-- **The decomposition group of the place of a `K_w`-point fixes its field** (draft §5,
splitglobal.tex l.15–17: the section of a point of `C_n` lands in `π₁(C_n)`). Let `F ⊆ E ⊆ Ω`,
`ι : E → K_w` a `K`-embedding and `v` a valuation subring of `Ω` with `v ∩ E = ι⁻¹(O_w)`. Then
every `σ ∈ Gal(Ω/F)` with `σ v = v` fixes `E` pointwise.

Proof: `K` is dense in `K_w`, so `K ⊆ F` is dense in `E` for the topology of `v ∩ E`. The value
group of `v` lies in the divisible hull of that of `v ∩ K`, since `Ω/F` is algebraic and
`v ∩ F` has the value group of `w`; as `σ` fixes `F`, it preserves the valuation of `v`. If
`d = σ e - e ≠ 0`, choose `k ∈ K` with `v(e - k) < v(d)`; then `v(σ(e - k)) < v(d)` too, and
`d = σ(e - k) - (e - k)` contradicts the ultrametric inequality. (In other words `E` lies in the
henselization of `F` at `v`, the fixed field of its decomposition group: J. Neukirch, *Algebraic
number theory*, Springer, 1999, Chapter II, §9.) -/
theorem apply_eq_of_mem_decompositionSubgroup [NumberField K] (E : IntermediateField F (Ω F))
    (w : HeightOneSpectrum (𝓞 K)) (ι : E →ₐ[K] w.adicCompletion K) (v : ValuationSubring (Ω F))
    (hv : v.comap (algebraMap E (Ω F)) =
      (w.adicCompletionIntegers K).comap (ι : E →+* w.adicCompletion K))
    {σ : Gal(Ω F / F)} (hσ : σ ∈ ValuationSubring.decompositionSubgroup F v) (e : E) :
    σ (e : Ω F) = e := by
  sorry

/-- **The inertia group of the place of a `K_w`-point maps onto that of `W`** (draft §5,
splitglobal.tex l.106–107: "the prescribed local point extends to the good model and its inertia
acts trivially"). Let `F/K` be a curve function field, `ι : F → K_w` a `K`-embedding and `v` a
valuation subring of `Ω` with `v ∩ F = ι⁻¹(O_w)` and `v ∩ K̄ = W`. Every `τ` in the inertia group
of `W` is the restriction of an element of the inertia group of `v` in `Gal(Ω/F)`.

Proof: the completion of `F` at `v ∩ F` is `K_w`, as `K ⊆ F` is dense in `K_w`. For finite
`K'/K` in `K̄`, the field `F K' = F ⊗_K K'` has completion algebra `K_w ⊗_K K'`, the product of
the completions of `K'` over `w`, so the extensions of `v ∩ F` to `F K'` correspond to the places
of `K'` over `w`, each restricting to its own place (J. Neukirch, *Algebraic number theory*,
Springer, 1999, Chapter II, §8). So `v ∩ F K̄` is the only extension of `v ∩ F` to `F K̄` over
`W`. Given `g` in the decomposition group of `W`, a lift `σ₁ ∈ Gal(Ω/F)` of `g` maps `v` to a
place over `v ∩ F K̄`, hence to `δ v` with `δ ∈ Gal(Ω/F K̄)` (A. J. Engler and A. Prestel,
*Valued fields*, Springer, 2005, Theorem 3.2.15), and `δ⁻¹ σ₁` fixes `v` and restricts to `g`.
The residue field of `v` is algebraic over that of `v ∩ F`, which lies in the residue field
`κ(w)` of `K_w`; so it equals the algebraically closed residue field of `W`. Hence a lift of `τ`
fixing `v` acts on it as `τ` does on that of `W`, trivially. Needs further decomposition. -/
theorem exists_mem_inertiaSubgroup_res_eq [NumberField K] (hF : IsCurveFunctionField K F)
    (w : HeightOneSpectrum (𝓞 K)) (ι : F →ₐ[K] w.adicCompletion K) (v : ValuationSubring (Ω F))
    (hvF : v.comap (algebraMap F (Ω F)) =
      (w.adicCompletionIntegers K).comap (ι : F →+* w.adicCompletion K))
    (W : ValuationSubring (Kbar K F)) (hvW : v.comap (algebraMap (Kbar K F) (Ω F)) = W)
    (τ : W.decompositionSubgroup K) (hτ : τ ∈ ValuationSubring.inertiaSubgroup K W) :
    ∃ σ : v.decompositionSubgroup F, σ ∈ ValuationSubring.inertiaSubgroup F v ∧
      res K F σ = τ := by
  -- the route through `ℚ̄_p` does not need `hF`
  have _ := hF
  exact exists_mem_inertiaSubgroup_res_eq_of_algHom w ι v hvF W hvW τ hτ

end SectionConjecture
