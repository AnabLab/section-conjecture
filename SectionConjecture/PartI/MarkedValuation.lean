import SectionConjecture.PartI.MarkTransport
import SectionConjecture.PartI.MarkRigidity
import SectionConjecture.PartI.LocalConstants

/-!
# Marked valuations carry the section

Draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.130–134), where the marks are the points of the
local sections (draft §8, `sec:joint`).

A *marked valuation* is a valuation subring `W` of `Ω_F` with a residue map `r : W → ℚ̄_p` whose
graph on the geometric function field `K̄ · F` is a marked residue graph (`markedResidueGraphs`),
with maximal domain: every element of nonzero residue is a unit of `W`. Given a mark `Z` with
maximal domain at a place `w` of `K` over `p` and an integral comparison `β` of the algebraic
closure of `K_w` with `ℚ̄_p`, `exists_markedValuation_of_markedPlace` produces, at every place `V`
of `K̄` over `w`, a marked valuation carrying the values of `f` on the decomposition group of `V`,
modulo the closure `Δ'` of the commutator subgroup of the geometric fundamental group.

* `exists_padicEmbedding_comap_eq`: every place `V` of `K̄` over `p` is the pullback of the
  integers of `ℚ̄_p` along an embedding `e : K̄ → ℚ̄_p` which on `K` is `β` for an integral
  comparison at the place `w` of `K` below `V`.
* The value map `u = β ∘ Z.r ∘ Z.c` of the mark on `K̄` agrees with `e` on `K`, so `u = e ∘ γ` for
  some `γ ∈ G_K`. A decomposition element `x` of `V` acts on `e` through some `g ∈ Gal(ℚ̄_p/ℚ_p)`
  (`exists_gqp_of_mem_decompositionSubgroup`), so `y = γ⁻¹ x γ` acts on `u` through `g`, and comes
  from a local Galois element `g'` (`exists_localGal_of_fixes`). `MarkedPlace.equivariant` gives
  a decomposition element `τ` of `Z.W` with class `f(y)` acting on `Z.r` through `g'`.
* Lift `f(γ)` to `h ∈ Gal(Ω_F/F)`. Then `W = h Z.W` with `r = β ∘ Z.r ∘ h⁻¹` is a marked valuation,
  and `h τ h⁻¹` is a decomposition element of `W` acting on `r` through `g`, with class
  `f(γ) f(y) f(γ)⁻¹`, which is `f(x)` modulo `Δ'`.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain IsLocalRing
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp integers mem_integers norm_gqp_apply)
open scoped _root_.NumberField Pointwise

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

variable {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField K]

/-- **Places of `K̄` over `p` come from `p`-adic embeddings.** Let `V` be a place of `K̄` over a
prime `p`, and `w` the place of `K` below it. Then for some integral comparison `β` of the algebraic
closure of `K_w` with `ℚ̄_p`, `V` is the pullback of the integers of `ℚ̄_p` along an embedding
`e : K̄ → ℚ̄_p` that restricts to `β` on `K`. (Draft Lemma 8.2, `lem:graph`, where the places over
`p` are compared through `ℚ̄_p`.) -/
theorem exists_padicEmbedding_comap_eq {p : ℕ} [Fact p.Prime] (V : ValuationSubring (Kbar K F))
    (hpV : V.valuation (p : Kbar K F) < 1) :
    ∃ (w : HeightOneSpectrum (𝓞 K))
      (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p),
      IsIntegralLocalEmbedding w β ∧ ∃ e : Kbar K F →+* Qpbar p,
        (integers (Qpbar p)).comap e = V ∧ ∀ a : K, e (algebraMap K (Kbar K F) a) =
          β (algebraMap (SAV.Place.finite w).Completion _
            (algebraMap K (SAV.Place.finite w).Completion a)) := by
  classical
  set VK := V.comap (algebraMap K (Kbar K F))
  -- the integers of `K` lie in `V ∩ K`
  have hR (r : 𝓞 K) : algebraMap (𝓞 K) K r ∈ VK := by
    change algebraMap K (Kbar K F) (r : K) ∈ V
    have hZ : IsIntegral ℤ (algebraMap K (Kbar K F) (r : K)) :=
      (NumberField.RingOfIntegers.isIntegral_coe r).map (Algebra.ofId K (Kbar K F))
    exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring
      (IsIntegral.map_of_comp_eq (Int.castRingHom V) (RingHom.id _)
        (RingHom.ext fun _ ↦ by simp) hZ)
  -- `p⁻¹ ∉ V`
  have hpinv : (p : K)⁻¹ ∉ VK := by
    intro h
    change algebraMap K (Kbar K F) (p : K)⁻¹ ∈ V at h
    have hp0 : (p : Kbar K F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [map_inv₀, map_natCast, ← V.valuation_le_one_iff, map_inv₀,
      inv_le_one₀ ((Valuation.pos_iff _).mpr hp0)] at h
    exact (not_lt.mpr h) hpV
  have hO : VK ≠ ⊤ := fun h ↦ hpinv (h ▸ trivial)
  let w : HeightOneSpectrum (𝓞 K) := WeilCurves.FunctionField.heightOneBelow VK hO hR
  have hVK : HeightOneSpectrum.valuationSubringAtPrime K w = VK :=
    WeilCurves.FunctionField.valuationSubringAtPrime_heightOneBelow VK hO hR
  have hpw : (p : 𝓞 K) ∈ w.asIdeal := by
    refine WeilCurves.FunctionField.mem_heightOneBelow.mpr ?_
    rw [ValuationSubring.mem_nonunits_iff_or, map_natCast]
    exact Or.inr hpinv
  have hB : (w.valuation K).valuationSubring ≠ ⊤ := by
    intro h
    have hm : (p : K)⁻¹ ∈ (w.valuation K).valuationSubring := h ▸ trivial
    have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [Valuation.mem_valuationSubring_iff, map_inv₀,
      inv_le_one₀ ((Valuation.pos_iff _).mpr hp0)] at hm
    have hlt : w.valuation K (p : K) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := K) (p : 𝓞 K)).mpr hpw
    exact (not_lt.mpr hm) hlt
  have hVB : VK = (w.valuation K).valuationSubring :=
    hVK ▸ ValuationSubring.eq_of_le_of_ne_top _
      (HeightOneSpectrum.valuationSubringAtPrime_le_valuation (K := K) w) hB
  have hnorm (a : K) :
      ‖algebraMap K (SAV.Place.finite w).Completion a‖ ≤ 1 ↔ a ∈ VK := by
    change ‖algebraMap K (w.adicCompletion K) a‖ ≤ 1 ↔ _
    have h1 : Valued.v (algebraMap K (w.adicCompletion K) a) = w.valuation K a :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w a
    rw [Valued.toNormedField.norm_le_one_iff, h1, hVB]
    rfl
  have hw : ‖(p : (SAV.Place.finite w).Completion)‖ < 1 := by
    by_contra h
    refine hpinv ((hnorm _).mp ?_)
    rw [map_inv₀, map_natCast, norm_inv]
    exact inv_le_one_of_one_le₀ (not_lt.mp h)
  obtain ⟨β, hβ⟩ := exists_integralLocalEmbedding w hw
  set Kw := (SAV.Place.finite w).Completion
  let e₁ : K →+* Qpbar p :=
    β.comp ((algebraMap Kw (AlgebraicClosure Kw)).comp (algebraMap K Kw))
  have he₁ (a : K) : ‖e₁ a‖ ≤ 1 ↔ a ∈ VK :=
    (norm_le_one_iff_of_isIntegralLocalEmbedding hβ _).trans (hnorm a)
  let : Algebra K (Qpbar p) := e₁.toAlgebra
  let e₀ : Kbar K F →ₐ[K] Qpbar p := IsAlgClosed.lift
  have he₀ (a : K) : e₀ (algebraMap K (Kbar K F) a) = e₁ a := e₀.commutes a
  set V₀ := (integers (Qpbar p)).comap (e₀ : Kbar K F →+* Qpbar p)
  have hV₀ : V₀.comap (algebraMap K (Kbar K F)) = V.comap (algebraMap K (Kbar K F)) := by
    ext a
    change e₀ (algebraMap K (Kbar K F) a) ∈ integers (Qpbar p) ↔ a ∈ VK
    rw [he₀, mem_integers, he₁]
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_eq_comap V₀ V hV₀
  refine ⟨w, β, hβ,
    (e₀ : Kbar K F →+* Qpbar p).comp ((σ⁻¹ : Gal(Kbar K F / K)) : Kbar K F →+* Kbar K F), ?_,
    fun a ↦ ?_⟩
  · rw [← hσ]
    ext x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  · change e₀ (σ⁻¹ (algebraMap K (Kbar K F) a)) = _
    rw [AlgEquiv.commutes, he₀]
    rfl

/-- The value map of a mark on the algebraic constants intertwines the restriction of a local
Galois element with that element. -/
theorem MarkedPlace.r_c_autCongr {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {v : SAV.Place K} (Z : MarkedPlace φ f v) (g : SAV.GK v.Completion) (x : Kbar K F) :
    Z.r (Z.c ((φ.autCongr ((v.lift K).res g)) x)) = g (Z.r (Z.c x)) := by
  obtain ⟨y, rfl⟩ := φ.surjective x
  change Z.r (Z.c (φ (((v.lift K).res g) (φ.symm (φ y))))) = g (Z.r (Z.c (φ y)))
  rw [φ.symm_apply_apply, Z.on_constants, Z.on_constants]
  exact (v.lift K).res_spec g y

/-- **A marked valuation carries the section at a place over `w`** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.130–134; draft §8, `sec:joint`, where the marks are the points of the local
sections). Write `Δ'` for the closure of the commutator subgroup of the geometric fundamental
group. Let `Z` be a mark of `f` with maximal domain at a place `w` of `K`, `β` an integral
comparison of the algebraic closure of `K_w` with `ℚ̄_p`, and `V` the pullback of the integers of
`ℚ̄_p` along an embedding `e : K̄ → ℚ̄_p` that restricts to `β` on `K`. Then some valuation subring
`W` of `Ω_F` with a residue map `r : W → ℚ̄_p` with maximal domain has a marked residue graph on
`K̄ · F`, and carries the values of `f` on the decomposition group of `V` modulo `Δ'`: each is,
modulo `Δ'`, the class of a decomposition element of `W` acting on `r` through `Gal(ℚ̄_p/ℚ_p)`.

Proof. The value map `u = β ∘ Z.r ∘ Z.c` agrees with `e` on `K`, so `u = e ∘ γ` with `γ ∈ G_K`.
Lift `f(γ)` to `h ∈ Gal(Ω_F/F)`, and put `W = h Z.W` and `r = β ∘ Z.r ∘ h⁻¹`; their graph is
`twistedMarkedGraph Z h⁻¹ β`. A decomposition element `x` of `V` acts on `e` through some
`g ∈ Gal(ℚ̄_p/ℚ_p)` (`exists_gqp_of_mem_decompositionSubgroup`), so `y = γ⁻¹ x γ` acts on `u`
through `g`. Hence `g` fixes the image of `K`, and comes from a local Galois element `g'`
(`exists_localGal_of_fixes`), whose restriction to the constants is `y`. `MarkedPlace.equivariant`
gives a decomposition element `τ` of `Z.W` with class `f(y)`, acting on `Z.r` through `g'`. Then
`h τ h⁻¹` acts on `r` through `g`, and its class `f(γ) f(y) f(γ)⁻¹` is `f(x)` modulo `Δ'`. -/
theorem exists_markedValuation_of_markedPlace {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F}
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {p : ℕ} [Fact p.Prime] {w : HeightOneSpectrum (𝓞 K)}
    (Z : MarkedPlace φ f (SAV.Place.finite w)) (hZ : Z.HasMaximalDomain)
    {β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p}
    (hβ : IsIntegralLocalEmbedding w β) (e : Kbar K F →+* Qpbar p)
    (he : ∀ a : K, e (algebraMap K (Kbar K F) a) =
      β (algebraMap (SAV.Place.finite w).Completion _
        (algebraMap K (SAV.Place.finite w).Completion a))) :
    ∃ (W : ValuationSubring (Ω F)) (r : W →+* Qpbar p),
      {z : Ω F × Qpbar p | z.1 ∈ geomField K F ∧ ∃ hz : z.1 ∈ W, r ⟨z.1, hz⟩ = z.2} ∈
        markedResidueGraphs φ f p ∧ (∀ z : W, r z ≠ 0 → (z : Ω F)⁻¹ ∈ W) ∧
      ∀ x ∈ ValuationSubring.decompositionSubgroup K ((integers (Qpbar p)).comap e),
        ∃ σ ∈ ValuationSubring.decompositionSubgroup F W,
        (∃ g : GQp p, ∀ z (hz : z ∈ W) (hz' : σ z ∈ W), r ⟨σ z, hz'⟩ = g (r ⟨z, hz⟩)) ∧
        (σ : Pi1 K F) * (f x)⁻¹ ∈
          (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  classical
  set Kw := (SAV.Place.finite w).Completion
  -- the value map of the mark on the constants, and its comparison with `e`
  let u : Kbar K F →+* Qpbar p := β.comp (Z.r.toRingHom.comp Z.c.toRingHom)
  have huK (a : K) : u (algebraMap K (Kbar K F) a) = β (algebraMap K (AlgebraicClosure Kw) a) := by
    change β (Z.r (Z.c (algebraMap K (Kbar K F) a))) = _
    rw [Z.c.commutes, Z.r.commutes]
  have hue (a : K) : u (algebraMap K (Kbar K F) a) = e (algebraMap K (Kbar K F) a) := by
    rw [huK, he, ← IsScalarTower.algebraMap_apply]
  let : Algebra (Kbar K F) (Qpbar p) := e.toAlgebra
  let : Algebra K (Qpbar p) := (e.comp (algebraMap K (Kbar K F))).toAlgebra
  have : IsScalarTower K (Kbar K F) (Qpbar p) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let u' : Kbar K F →ₐ[K] Qpbar p := ⟨u, hue⟩
  let γ := Normal.algHomEquivAut (E := Kbar K F) K (Qpbar p) u'
  have hγ (x : Kbar K F) : e (γ x) = u x :=
    DFunLike.congr_fun ((Normal.algHomEquivAut (E := Kbar K F) K (Qpbar p)).symm_apply_apply u') x
  -- the marked valuation
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (f γ)
  set W := Z.W.comap ((h⁻¹ : Gal(Ω F / F)) : Ω F →+* Ω F)
  let r : W →+* Qpbar p := β.comp (Z.r.toRingHom.comp
    (((h⁻¹ : Gal(Ω F / F)) : Ω F →+* Ω F).restrict W Z.W fun _ hz ↦ hz))
  have hr (z : Ω F) (hz : z ∈ W) : r ⟨z, hz⟩ = β (Z.r ⟨h⁻¹ z, hz⟩) := rfl
  have hZr (a b : Ω F) (ha : a ∈ Z.W) (hb : b ∈ Z.W) (hab : a = b) :
      Z.r ⟨a, ha⟩ = Z.r ⟨b, hb⟩ := by
    subst hab
    rfl
  refine ⟨W, r, ⟨w, Z, h⁻¹, β, hZ, hβ, rfl⟩, fun ⟨z, hz⟩ hrz ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hr] at hrz
    have h1 : Z.r ⟨h⁻¹ z, hz⟩ ≠ 0 := fun h0 ↦ hrz (by rw [h0, map_zero])
    have h2 := hZ _ h1
    change h⁻¹ z⁻¹ ∈ Z.W
    rw [map_inv₀]
    exact h2
  -- a decomposition element of `V` acts on `e` through `Gal(ℚ̄_p/ℚ_p)`
  obtain ⟨g, hg⟩ := exists_gqp_of_mem_decompositionSubgroup e x hx
  set y := γ⁻¹ * x * γ with hydef
  have hγγ (z : Kbar K F) : γ (γ⁻¹ z) = z := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have huy (z : Kbar K F) : u (y z) = g (u z) := by
    rw [← hγ, ← hγ]
    change e (γ (γ⁻¹ (x (γ z)))) = _
    rw [hγγ, hg]
  have hfix (a : K) : g (β (algebraMap K _ a)) = β (algebraMap K _ a) := by
    rw [← huK, ← huy, AlgEquiv.commutes]
  obtain ⟨g', hg'⟩ := exists_localGal_of_fixes hβ g hfix
  have hy : φ.autCongr (((SAV.Place.finite w).lift K).res g') = y := by
    refine AlgEquiv.ext fun z ↦ u.injective ?_
    change β (Z.r (Z.c _)) = _
    rw [MarkedPlace.r_c_autCongr, hg', huy]
    rfl
  obtain ⟨τ, hτf, hτr⟩ := Z.equivariant g'
  rw [hy] at hτf
  have hτW := apply_mem_iff_of_mem_decomposition τ.2
  have hhh (z : Ω F) : h⁻¹ (h z) = z := by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  set σ := h * τ.val * h⁻¹ with hσdef
  have hσW (z : Ω F) : σ z ∈ W ↔ z ∈ W := by
    change h⁻¹ (h (τ.val (h⁻¹ z))) ∈ Z.W ↔ h⁻¹ z ∈ Z.W
    rw [hhh, hτW]
  refine ⟨σ, mem_decompositionSubgroup_of_forall hσW, ⟨g, fun z hz hz' ↦ ?_⟩, ?_⟩
  · have hτz : τ.val (h⁻¹ z) ∈ Z.W := (hτW _).mpr hz
    rw [hr, hr, hZr (h⁻¹ (σ z)) (τ.val (h⁻¹ z)) hz' hτz (hhh (τ.val (h⁻¹ z))), ← hg']
    exact congrArg β (hτr ⟨h⁻¹ z, hz⟩)
  -- the class modulo `Δ'`
  set N := (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure
  have : N.Normal := Subgroup.is_normal_topologicalClosure _
  let q := QuotientGroup.mk' N
  have hqf (a b : GK K F) : q (f (a * b)) = q (f a) * q (f b) := by
    have h1 := (QuotientGroup.eq_one_iff _).mpr (hab a b)
    change q _ = 1 at h1
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul] at h1
    exact h1
  let fq : GK K F →* Pi1 K F ⧸ N := MonoidHom.mk' (fun a ↦ q (f a)) hqf
  have hx : x = γ * y * γ⁻¹ := by
    rw [hydef]
    group
  have hfx : q (f x) = q (f γ) * q (f y) * (q (f γ))⁻¹ := by
    have h1 : fq x = fq γ * fq y * (fq γ)⁻¹ := by rw [hx, map_mul, map_mul, map_inv]
    exact h1
  have hqσ : q (σ : Pi1 K F) = q (f γ) * q (f y) * (q (f γ))⁻¹ := by
    rw [hσdef, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_mul,
      map_inv, hh, hτf]
  refine (QuotientGroup.eq_one_iff _).mp ?_
  change q _ = 1
  rw [map_mul, map_inv, hqσ, hfx, mul_inv_cancel]

end SectionConjecture.PartI
