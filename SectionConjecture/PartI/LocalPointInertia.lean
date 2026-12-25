import SectionConjecture.PartI.MetroTower
import SectionConjecture.PartI.LocalPointPlace
import SectionConjecture.Standard.InertiaSpecialization
import TauCeti.RingTheory.Valuation.Center

/-!
# The section of a local point on inertia

For `exists_conjAut_eq_one_mul_inv_mem_abelianLevel` (draft §5, splitglobal.tex l.15–17 and
l.104–108: "the prescribed local point extends to the good model and its inertia acts trivially
on `Δ`").

* `exists_mem_specialInertia_conj_mem_coverSubgroup`: if the cover `C_n` has a point over the
  completion `K_w`, `W` is a place of `K̄` over `w` and `X` has good reduction at `W ∩ K`, then
  every `τ` in the inertia group of `W` lifts to an element of `specialInertia`, a
  `Δ_X`-conjugate of which lies in `π₁(C_n) = coverSubgroup f p n`. This is the value at `τ` of
  the section of the local point.
* `conjAut_eq_one_of_mem_specialInertia`: at a place of good reduction of residue characteristic
  `≠ p`, such an element acts trivially on `Δ`
  (`Standard.geomProPMk_eq_one_of_mem_specialInertia`).
* `exists_heightOneSpectrum_of_ringChar_ne_zero` and `coe_eq_one_of_ringChar_eq_zero`: a place
  of `K̄` of positive residue characteristic lies over a finite place of `K`, and one of residue
  characteristic zero has trivial inertia.
-/

noncomputable section

namespace SectionConjecture

open TauCeti AlgebraicGeometry CategoryTheory IsDedekindDomain NumberField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **The section of a local point on inertia** (draft §5, splitglobal.tex l.15–17, "`s_p` is
the pro-`p` abelian section of a local point", and l.106–107, "the prescribed local point extends
to the good model"). Let `W` be a place of `K̄` over the finite place `w` of `K`, at which `X` has
good reduction, and let `τ` be in the inertia group of `W`. If the cover `C_n` has a `K_w`-point
`z'`, some `x ∈ π₁(X_{K^{sh}}) = inertiaPreimage K F W` lifting `τ` lies in `specialInertia`, and
a `Δ_X`-conjugate of `x` lies in `π₁(C_n) = coverSubgroup f p n`.

Take for `x` the value at `τ` of the section of the point `z = π_n ∘ z'` of `X(K_w)`. As `z`
lifts to the finite étale cover `C_n → X`, the section maps `G_{K_w}` into a conjugate of
`π₁(C_n)` (A. Grothendieck, *SGA 1*, Exp. V, Prop. 8.2: `π₁(X)` is the Galois group of the
maximal unramified extension of `F`, and finite étale covers of `X` correspond to open
subgroups); the conjugating element may be taken in `Δ_X`, since `π₁(C_n) → G_K` is onto. The
point extends to the good model `𝒳` over `W ∩ K` (valuative criterion), so the section maps the
inertia group of `W` into the kernel of `π₁(X_{K^{sh}}) → π₁(𝒳_{O^{sh}})`, which lies in
`specialInertia` (*SGA 1*, Exp. X, Thm 3.1, purity, as in
`Standard.geomPi1_sup_specialInertia`). Concretely, the section is realized by the decomposition
group `D_v` of a place `v` of `Ω` over `W` attached to `z` (the restriction of the valuation of
`K_w` along `F → K_w` if `z` is the generic point, otherwise its composite with the place of the
closed point `z`); `D_v → D_W ≅ G_{K_w}` is onto and `κ(v) = κ(W)`, so a lift of `τ` even lies in
the inertia group of `v`. Needs further decomposition: the project does not yet attach a place of
`Ω` or a section to a `K_w`-point of `X`. -/
theorem exists_mem_specialInertia_conj_mem_coverSubgroup [NumberField K]
    (hF : IsCurveFunctionField K F) (f : GK K F → Pi1 K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g) (p : ℕ) [Fact p.Prime]
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (𝒞 : CoverTower f p) (w : HeightOneSpectrum (𝓞 K)) (W : ValuationSubring (Kbar K F))
    (hwW : ∀ r : 𝓞 K, r ∈ w.asIdeal ↔ algebraMap K (Kbar K F) (r : K) ∈ W.nonunits)
    (hgood : 𝒞.X.HasGoodReduction (W.comap (algebraMap K (Kbar K F)))) (n : ℕ)
    (z' : SAV.spec K (w.adicCompletion K) ⟶ (𝒞.C n).toOver)
    (τ : W.decompositionSubgroup K) (hτ : τ ∈ ValuationSubring.inertiaSubgroup K W) :
    ∃ x : Standard.inertiaPreimage K F W, x ∈ Standard.specialInertia K F W ∧
      pi1Res K F x = τ ∧
        ∃ a ∈ (pi1Res K F).ker, a * (x : Pi1 K F) * a⁻¹ ∈ coverSubgroup f p n := by
  set E := coverField f p n
  have hE := isCurveFunctionField_coverField hF f hcont hres p n fun g h ↦ hab g h n
  obtain ⟨ι⟩ := Standard.nonempty_algHom_adicCompletion_of_point (𝒞.C n) (𝒞.ηC n)
    (𝒞.flat_ηC n) (𝒞.mono_ηC n) w z'
  obtain ⟨v, hvW, hvE⟩ := exists_valuationSubring_comap_eq_of_algHom E hE.algClosed w ι W hwW
  let ι₀ : F →ₐ[K] w.adicCompletion K := ι.comp (IsScalarTower.toAlgHom K F E)
  have hvF : v.comap (algebraMap F (Ω F)) =
      (w.adicCompletionIntegers K).comap (ι₀ : F →+* w.adicCompletion K) := by
    rw [IsScalarTower.algebraMap_eq F E (Ω F), ← ValuationSubring.comap_comap, hvE,
      ValuationSubring.comap_comap]
    rfl
  obtain ⟨σ, hσI, hστ⟩ := exists_mem_inertiaSubgroup_res_eq hF w ι₀ v hvF W hvW τ hτ
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hfix : E.fixingSubgroup = (coverSubgroup f p n).comap (QuotientGroup.mk' _) :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, (Subgroup.isClosed_of_isOpen _
      (isOpen_coverSubgroup hF f hcont hres p n fun g h ↦ hab g h n)).preimage
        QuotientGroup.continuous_mk⟩
  have hσE : (σ : Gal(Ω F / F)) ∈ E.fixingSubgroup := fun e ↦
    apply_eq_of_mem_decompositionSubgroup E w ι v hvE σ.2 e
  rw [hfix] at hσE
  have hx : ((σ : Gal(Ω F / F)) : Pi1 K F) ∈ Standard.inertiaOverSet K F W :=
    ⟨v, hvW, σ, hσI, rfl⟩
  refine ⟨⟨_, Standard.inertiaOverSet_subset W hx⟩,
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hx), hστ, 1, one_mem _, ?_⟩
  simpa using hσE

/-- At a place of good reduction of residue characteristic `≠ p`, the elements of
`specialInertia` act trivially on `Δ`: their commutators with `Δ_X` lie in `Δ_X ∩ specialInertia`,
which dies in `Δ` (`Standard.geomProPMk_eq_one_of_mem_specialInertia`; A. Grothendieck, *SGA 1*,
Exp. X, Thm 3.8 and Cor. 3.9). -/
theorem conjAut_eq_one_of_mem_specialInertia [NumberField K] (hF : IsCurveFunctionField K F)
    (p : ℕ) [Fact p.Prime] (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver)
    (hflat : Flat ηX.left) (hmono : Mono ηX.left) (W : ValuationSubring (Kbar K F))
    (hW : ringChar (IsLocalRing.ResidueField W) ≠ p)
    (hgood : X.HasGoodReduction (W.comap (algebraMap K (Kbar K F))))
    {y : Standard.inertiaPreimage K F W} (hy : y ∈ Standard.specialInertia K F W) :
    conjAut K F p y = 1 := by
  have hle := Standard.ker_pi1Res_le_inertiaPreimage (K := K) (F := F) W
  ext z
  obtain ⟨e, rfl⟩ := geomProPMk_surjective K F p z
  rw [conjAut_mk, ContinuousAut.one_apply]
  have h1 : geomProPMk K F p (conjGeom K F y e * e⁻¹) = 1 := by
    refine Standard.geomProPMk_eq_one_of_mem_specialInertia hF p X ηX hflat hmono W hW hgood _ ?_
    have : Subgroup.inclusion hle (conjGeom K F y e * e⁻¹) =
        y * (Subgroup.inclusion hle e * y⁻¹ * (Subgroup.inclusion hle e)⁻¹) :=
      Subtype.ext (by simp [mul_assoc])
    rw [this]
    exact mul_mem hy ((inferInstance : (Standard.specialInertia K F W).Normal).conj_mem _
      (inv_mem hy) _)
  rwa [map_mul, map_inv, mul_inv_eq_one] at h1

private theorem mem_nonunits_comap {L L' : Type*} [Field L] [Field L'] (φ : L →+* L')
    (A : ValuationSubring L') (a : L) : a ∈ (A.comap φ).nonunits ↔ φ a ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

private theorem natCast_mem_nonunits_iff {L : Type*} [Field L] (A : ValuationSubring L) (m : ℕ) :
    (m : L) ∈ A.nonunits ↔ ringChar (IsLocalRing.ResidueField A) ∣ m := by
  rw [show (m : L) = ((m : A) : L) from rfl, ValuationSubring.coe_mem_nonunits_iff,
    ← IsLocalRing.residue_eq_zero_iff, map_natCast, ringChar.spec]

/-- A place `W` of `K̄` of positive residue characteristic lies over a finite place `w` of `K`:
`w` is the centre of `W ∩ K` on `𝓞 K`. -/
theorem exists_heightOneSpectrum_of_ringChar_ne_zero [NumberField K]
    (W : ValuationSubring (Kbar K F)) (h0 : ringChar (IsLocalRing.ResidueField W) ≠ 0) :
    ∃ w : HeightOneSpectrum (𝓞 K),
      ∀ r : 𝓞 K, r ∈ w.asIdeal ↔ algebraMap K (Kbar K F) (r : K) ∈ W.nonunits := by
  set O := W.comap (algebraMap K (Kbar K F))
  have hR : ∀ r : 𝓞 K, O.valuation (algebraMap (𝓞 K) K r) ≤ 1 := fun r => by
    rw [O.valuation_le_one_iff, ValuationSubring.mem_comap]
    have hr : IsIntegral ℤ (algebraMap K (Kbar K F) (r : K)) :=
      (RingOfIntegers.isIntegral_coe r).map (IsScalarTower.toAlgHom ℤ K (Kbar K F))
    obtain ⟨u, hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := W) (hr.tower_top (A := W))
    rw [← hu]
    exact u.2
  have hlt (r : K) : O.valuation r < 1 ↔ algebraMap K (Kbar K F) r ∈ W.nonunits := by
    rw [← ValuationSubring.mem_nonunits_iff, mem_nonunits_comap]
  set ℓ := ringChar (IsLocalRing.ResidueField W)
  have : O.valuation.IsNontrivial := by
    refine ⟨(ℓ : K), ?_, ?_⟩
    · rw [Ne, Valuation.zero_iff]
      exact Nat.cast_ne_zero.mpr h0
    · refine ne_of_lt ((hlt _).mpr ?_)
      rw [map_natCast, natCast_mem_nonunits_iff]
  refine ⟨Valuation.heightOneSpectrum (𝓞 K) O.valuation hR, fun r => ?_⟩
  rw [Valuation.asIdeal_heightOneSpectrum, Valuation.mem_centerIdeal, hlt]

/-- At a place `W` of `K̄` over the finite place `w`, the primes outside `w` have residue
characteristic different from that of `W`. -/
theorem ringChar_eq_of_natCast_mem_asIdeal [NumberField K] {W : ValuationSubring (Kbar K F)}
    {w : HeightOneSpectrum (𝓞 K)}
    (hwW : ∀ r : 𝓞 K, r ∈ w.asIdeal ↔ algebraMap K (Kbar K F) (r : K) ∈ W.nonunits)
    {q : ℕ} (hq : q.Prime) (hqw : ((q : ℕ) : 𝓞 K) ∈ w.asIdeal) :
    ringChar (IsLocalRing.ResidueField W) = q := by
  have hcast : (((q : ℕ) : 𝓞 K) : K) = (q : K) := by simp
  rw [hwW, hcast, map_natCast, natCast_mem_nonunits_iff] at hqw
  exact ((Nat.dvd_prime hq).mp hqw).resolve_left CharP.ringChar_ne_one

private theorem residue_smul_eq_of_mem_inertia (W : ValuationSubring (Kbar K F))
    (τ : W.decompositionSubgroup K) (hτ : τ ∈ ValuationSubring.inertiaSubgroup K W) (z : W) :
    IsLocalRing.residue W (τ • z) = IsLocalRing.residue W z := by
  rw [IsLocalRing.ResidueField.residue_smul]
  change MulSemiringAction.toRingAut (W.decompositionSubgroup K)
    (IsLocalRing.ResidueField W) τ (IsLocalRing.residue W z) = _
  rw [MonoidHom.mem_ker.mp hτ]
  rfl

/-- At a place `W` of `K̄` of residue characteristic zero the inertia group is trivial: such a
place contains `ℚ`, hence every algebraic number, so its residue map is injective. -/
theorem coe_eq_one_of_ringChar_eq_zero [NumberField K] (W : ValuationSubring (Kbar K F))
    (h0 : ringChar (IsLocalRing.ResidueField W) = 0) (τ : W.decompositionSubgroup K)
    (hτ : τ ∈ ValuationSubring.inertiaSubgroup K W) : (τ : GK K F) = 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharP (IsLocalRing.ResidueField W) 0 := h0 ▸ ringChar.charP _
  have : CharZero (IsLocalRing.ResidueField W) := CharP.charP_to_charZero _
  have : Algebra.IsAlgebraic ℚ (Kbar K F) := Algebra.IsAlgebraic.trans ℚ K (Kbar K F)
  have hmem (y : Kbar K F) : y ∈ W := by
    have hy : IsAlgebraic ℤ y :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ (Kbar K F)).mpr (Algebra.IsAlgebraic.isAlgebraic y)
    obtain ⟨m, hm, hmy⟩ := hy.exists_integral_multiple
    obtain ⟨u, hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := W) (hmy.tower_top (A := W))
    have hunit : IsUnit (m : W) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_intCast]
      exact Int.cast_ne_zero.mpr hm
    obtain ⟨v, hv⟩ := hunit
    have hm0 : (m : Kbar K F) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hinv : (m : Kbar K F)⁻¹ ∈ W := by
      have h1 : ((v : W) : Kbar K F) * (((v⁻¹ : Wˣ) : W) : Kbar K F) = 1 :=
        congrArg Subtype.val v.mul_inv
      rw [hv] at h1
      have h2 : (((v⁻¹ : Wˣ) : W) : Kbar K F) = (m : Kbar K F)⁻¹ :=
        eq_inv_of_mul_eq_one_right (by simpa using h1)
      rw [← h2]
      exact SetLike.coe_mem _
    have hmy' : (m : Kbar K F) * y = u := by
      rw [← zsmul_eq_mul, ← hu]
      rfl
    have : y = (u : Kbar K F) * (m : Kbar K F)⁻¹ := by
      rw [← hmy', mul_comm, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
    rw [this]
    exact mul_mem u.2 hinv
  refine AlgEquiv.ext fun y => ?_
  rw [AlgEquiv.one_apply]
  by_contra hne
  have hd : ((τ : GK K F) y : Kbar K F) - y ≠ 0 := sub_ne_zero.mpr hne
  set z : W := ⟨y, hmem y⟩
  have hz : τ • z - z ∈ IsLocalRing.maximalIdeal W := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, residue_smul_eq_of_mem_inertia W τ hτ z,
      sub_self]
  refine (IsLocalRing.mem_maximalIdeal _).mp hz (isUnit_iff_exists_inv.mpr
    ⟨⟨(((τ : GK K F) y : Kbar K F) - y)⁻¹, hmem _⟩, Subtype.ext ?_⟩)
  change (((τ : GK K F) y : Kbar K F) - y) * (((τ : GK K F) y : Kbar K F) - y)⁻¹ = 1
  exact mul_inv_cancel₀ hd

end SectionConjecture
