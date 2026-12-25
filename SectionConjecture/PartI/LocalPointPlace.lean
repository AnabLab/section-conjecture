import SectionConjecture.Curves.Pi1
import SectionConjecture.PartI.LocalPointLift
import SectionConjecture.Standard.GenericLocalPoint
import SectionConjecture.PartI.LocalPointExtension
import SectionConjecture.Standard.ValuationConjugate
import OAI.RingTheory.LogValuation.Extension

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
`E`, restriction `Gal(Ω/E) → G_K` is onto, and `v = σ v'` for a lift `σ` of `g` works.

Proof: from `OAI.RingTheory.LogValuation.exists_subring_extension`,
`comap_algebraMap_eq_of_mem_nonunits_iff`, `Standard.exists_smul_eq_of_comap_eq` and
`exists_mem_fixingSubgroup_res_eq`. -/
theorem exists_valuationSubring_comap_eq_of_algHom [NumberField K]
    (E : IntermediateField F (Ω F)) (hE : ∀ x : E, IsAlgebraic K x → x ∈ (algebraMap K E).range)
    (w : HeightOneSpectrum (𝓞 K)) (ι : E →ₐ[K] w.adicCompletion K)
    (W : ValuationSubring (Kbar K F))
    (hwW : ∀ r : 𝓞 K, r ∈ w.asIdeal ↔ algebraMap K (Kbar K F) (r : K) ∈ W.nonunits) :
    ∃ v : ValuationSubring (Ω F), v.comap (algebraMap (Kbar K F) (Ω F)) = W ∧
      v.comap (algebraMap E (Ω F)) =
        (w.adicCompletionIntegers K).comap (ι : E →+* w.adicCompletion K) := by
  obtain ⟨v', hv'⟩ := OAI.RingTheory.LogValuation.exists_subring_extension
    ((w.adicCompletionIntegers K).comap (ι : E →+* w.adicCompletion K)) (algebraMap E (Ω F))
  -- `v' ∩ K̄` and `W` lie over the same valuation ring `(𝓞 K)_w` of `K`
  have hK : (v'.comap (algebraMap (Kbar K F) (Ω F))).comap (algebraMap K (Kbar K F)) =
      W.comap (algebraMap K (Kbar K F)) := by
    rw [comap_algebraMap_eq_of_mem_nonunits_iff w W hwW]
    ext x
    rw [Valuation.mem_valuationSubring_iff]
    change algebraMap K E x ∈ v'.comap (algebraMap E (Ω F)) ↔ _
    rw [hv']
    change ι (algebraMap K E x) ∈ w.adicCompletionIntegers K ↔ _
    have hval : Valued.v (algebraMap K (w.adicCompletion K) x) = w.valuation K x :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w x
    rw [ι.commutes, HeightOneSpectrum.mem_adicCompletionIntegers, hval]
  obtain ⟨g, hg⟩ := Standard.exists_smul_eq_of_comap_eq hK
  obtain ⟨σ, hσE, hσg⟩ := exists_mem_fixingSubgroup_res_eq E hE g
  open scoped Pointwise in
  refine ⟨σ • v', ?_, ?_⟩
  · rw [← hg]
    ext c
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_comap]
    have h : algebraMap (Kbar K F) (Ω F) (g⁻¹ • c) = σ⁻¹ • algebraMap (Kbar K F) (Ω F) c := by
      rw [AlgEquiv.smul_def, AlgEquiv.smul_def, ← hσg, ← map_inv]
      exact res_apply_coe K F σ⁻¹ c
    rw [h]
  · rw [← hv']
    ext y
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
      ValuationSubring.mem_comap]
    have h : σ⁻¹ • algebraMap E (Ω F) y = algebraMap E (Ω F) y :=
      (mem_fixingSubgroup_iff _).mp (inv_mem hσE) _ y.2
    rw [h]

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
  -- `y z ∈ v` for some `y ∈ F×`: `z` is algebraic over `F`, the fraction field of `v ∩ F`.
  have exists_mul_mem : ∀ z : Ω F, ∃ y : F, y ≠ 0 ∧ algebraMap F (Ω F) y * z ∈ v := by
    intro z
    set R := v.comap (algebraMap F (Ω F))
    let _ : Algebra R v := (RingHom.codRestrict (algebraMap R (Ω F)) v.toSubring
      fun x => x.2).toAlgebra
    have _ : IsScalarTower R v (Ω F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hz : IsAlgebraic R z :=
      (IsFractionRing.isAlgebraic_iff R F (Ω F)).mpr (Algebra.IsAlgebraic.isAlgebraic z)
    obtain ⟨y, hy0, hyi⟩ := hz.exists_integral_multiple
    refine ⟨y, fun h => hy0 (Subtype.ext h), ?_⟩
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hyi.tower_top (A := v))
    have h2 : (t : Ω F) = algebraMap F (Ω F) y * z := by
      change algebraMap v (Ω F) t = _
      rw [ht, Algebra.smul_def]; rfl
    exact h2 ▸ t.2
  have lt_one_iff : ∀ {x : Ω F}, x ≠ 0 → (v.valuation x < 1 ↔ x⁻¹ ∉ v) := by
    intro x hx
    rw [← v.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀]
    exact (Valuation.pos_iff _).mpr hx
  -- With `d = σ e - e ≠ 0`, take `y ∈ F×` with `|y| ≤ |d|` and `k ∈ K` with `|e - k| < |y|`;
  -- `σ` fixes `y` and `k` and preserves `v`, so `|d / y| = |σ a - a| < 1` for `a = (e - k) / y`.
  by_contra hne
  set d : Ω F := σ (e : Ω F) - e
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hσv : ∀ x : Ω F, σ x ∈ v ↔ x ∈ v := by
    open scoped Pointwise in
    exact fun x => by
      have h : σ • v = v := hσ
      have := ValuationSubring.smul_mem_pointwise_smul_iff (g := σ) (S := v) (x := x)
      rwa [h] at this
  have hEv : ∀ a : E, (a : Ω F) ∈ v ↔ Valued.v (ι a) ≤ 1 := fun a => by
    change a ∈ v.comap (algebraMap E (Ω F)) ↔ _
    rw [hv]
    exact HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K w
  obtain ⟨y, hy0, hyv⟩ := exists_mul_mem d⁻¹
  set yE : E := algebraMap F E y
  have hyE : (yE : Ω F) = algebraMap F (Ω F) y := rfl
  have hιy : Valued.v (ι yE) ≠ 0 := by
    simpa [yE] using hy0
  obtain ⟨k, hk⟩ : ∃ k : K, Valued.v (ι e - algebraMap K _ k) < Valued.v (ι yE) := by
    have hs : {z | Valued.v (z - ι e) < Valued.v (ι yE)} ∈ nhds (ι e) := by
      rw [Valued.mem_nhds]
      refine ⟨Units.mk0 _ (by rw [Ne, Valuation.restrict_eq_zero_iff]; exact hιy), fun z hz => ?_⟩
      exact Valued.v.restrict_lt_iff.mp hz
    obtain ⟨k, hk⟩ := (w.denseRange_algebraMap K).mem_nhds hs
    exact ⟨k, by rwa [Valuation.map_sub_swap]⟩
  set a : E := (e - algebraMap K E k) / yE
  have hιa : Valued.v (ι a) < 1 := by
    rw [map_div₀, map_sub, AlgHom.commutes, map_div₀, div_lt_one₀ (zero_lt_iff.mpr hιy)]
    exact hk
  have ha : v.valuation (a : Ω F) < 1 := by
    rcases eq_or_ne a 0 with h0 | h0
    · simp [h0]
    rw [lt_one_iff (by simpa using h0), ← IntermediateField.coe_inv,
      hEv, map_inv₀, map_inv₀, not_le,
      one_lt_inv₀ ((Valuation.pos_iff _).mpr ((map_ne_zero ι).mpr h0))]
    exact hιa
  have hσa : v.valuation (σ (a : Ω F)) < 1 := by
    rcases eq_or_ne a 0 with h0 | h0
    · simp [h0]
    have h0' : (a : Ω F) ≠ 0 := by simpa using h0
    rw [lt_one_iff (by simpa using h0'), ← map_inv₀, hσv,
      ← lt_one_iff h0']
    exact ha
  have key : d / algebraMap F (Ω F) y = σ (a : Ω F) - a := by
    have hσk : σ (algebraMap K (Ω F) k) = algebraMap K (Ω F) k := by
      rw [IsScalarTower.algebraMap_apply K F (Ω F), AlgEquiv.commutes]
    have ha' : ((a : E) : Ω F) = ((e : Ω F) - algebraMap K (Ω F) k) / algebraMap F (Ω F) y := by
      have hk' : ((algebraMap K E k : E) : Ω F) = algebraMap K (Ω F) k := by
        rw [IsScalarTower.algebraMap_apply K F E, IsScalarTower.algebraMap_apply K F (Ω F)]; rfl
      simp [a, yE, hk']
    rw [ha', map_div₀, map_sub, AlgEquiv.commutes, hσk]
    simp only [d]
    ring
  have h1 : v.valuation (d / algebraMap F (Ω F) y) < 1 :=
    key ▸ (v.valuation.map_sub _ _).trans_lt (max_lt hσa ha)
  have h2 : v.valuation (algebraMap F (Ω F) y * d⁻¹) ≤ 1 := (v.valuation_le_one_iff _).mpr hyv
  have h3 := mul_lt_one_of_lt_of_le h1 h2
  rw [← map_mul, show d / algebraMap F (Ω F) y * (algebraMap F (Ω F) y * d⁻¹) = 1 by
    field_simp [hd, (map_ne_zero _).mpr hy0]] at h3
  simp at h3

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
