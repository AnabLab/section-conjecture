import SectionConjecture.Standard.CoverSpecialization.FieldExtension
import TauCeti.RingTheory.IntegralClosure.NormalizationFinite
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Domination by a valuation ring which is discrete at every finite level

Let `D` be a Noetherian local domain with fraction field `F`, `K` an algebraic extension of `F`
and `V` a valuation ring of `K` which dominates `D`. We construct a valuation ring `W` of `K`
with the same center as `V` on the integral closure of `D` in `K`, such that `W ∩ E` is a discrete
valuation ring for all sufficiently large finite subextensions `E` of `K / F`
(`exists_valuationSubring_discrete`).

This refines the classical fact that a Noetherian local domain is dominated by a discrete
valuation ring (Stacks Project, Tag 00PH). As there, we pass to an affine chart `D' = D[𝔪/x]` of
the blow-up at the closed point and take a minimal prime over `x`. At a finite level this gives a
one-dimensional Noetherian local domain, and all valuation rings of finite extensions which contain
it are discrete by the theorem of Krull and Akizuki.
-/

namespace SectionConjecture.Standard.CoverSpecialization

/-- An ideal `𝔟` of an `A`-algebra `B` is finitely generated if it contains the image of some `a`
such that `B / aB` is a Noetherian `A`-module. -/
theorem fg_of_isNoetherian_quotient {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (a : A)
    (𝔟 : Ideal B) (ha : algebraMap A B a ∈ 𝔟)
    (h : IsNoetherian A (B ⧸ LinearMap.range (LinearMap.lsmul A B a))) : 𝔟.FG := by
  let Q : Ideal B := Ideal.span {algebraMap A B a}
  have hPQ : LinearMap.range (LinearMap.lsmul A B a) = Q.restrictScalars A := by
    ext y
    simp [Q, Ideal.mem_span_singleton', Algebra.smul_def, eq_comm, mul_comm]
  rw [hPQ] at h
  have : IsNoetherian B (B ⧸ Q) :=
    isNoetherian_of_tower A (isNoetherian_of_linearEquiv
      (Submodule.Quotient.restrictScalarsEquiv A Q))
  refine Submodule.fg_of_fg_map_of_fg_inf_ker Q.mkQ (IsNoetherian.noetherian _) ?_
  rw [Submodule.ker_mkQ, inf_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 ha)]
  exact Submodule.fg_span_singleton _

/-- A nontrivial valuation ring of a finite extension of the fraction field of a one-dimensional
Noetherian domain `Λ` is discrete if it contains `Λ` (Krull–Akizuki). -/
theorem isDiscreteValuationRing_of_krullDimLE_one {Λ K₁ E : Type*} [CommRing Λ] [IsDomain Λ]
    [IsNoetherianRing Λ] [Ring.KrullDimLE 1 Λ] [Field K₁] [Algebra Λ K₁] [IsFractionRing Λ K₁]
    [Field E] [Algebra K₁ E] [Algebra Λ E] [IsScalarTower Λ K₁ E] [Module.Finite K₁ E]
    (R : ValuationSubring E) (hR : R ≠ ⊤) (h : ∀ a, algebraMap Λ E a ∈ R) :
    IsDiscreteValuationRing R := by
  let : Algebra Λ R := ((algebraMap Λ E).codRestrict R.toSubring h).toAlgebra
  have : IsScalarTower Λ R E := .of_algebraMap_eq fun _ ↦ rfl
  have hinj : Function.Injective (algebraMap Λ E) := by
    rw [IsScalarTower.algebraMap_eq Λ K₁ E]
    exact (algebraMap K₁ E).injective.comp (IsFractionRing.injective Λ K₁)
  have : Algebra.IsAlgebraic Λ E := by
    have : Algebra.IsAlgebraic Λ K₁ := IsLocalization.isAlgebraic K₁ (nonZeroDivisors Λ)
    exact Algebra.IsAlgebraic.trans Λ K₁ E
  have : IsNoetherianRing R := by
    rw [isNoetherianRing_iff_ideal_fg]
    intro 𝔟
    rcases eq_or_ne 𝔟 ⊥ with rfl | h0
    · exact Submodule.fg_bot
    obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have hea : IsAlgebraic Λ e := (isAlgebraic_algebraMap_iff (A := E)
      Subtype.val_injective).mp (Algebra.IsAlgebraic.isAlgebraic (e : E))
    obtain ⟨a, ha0, hea⟩ := hea.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero he0)
    refine fg_of_isNoetherian_quotient a 𝔟 (𝔟.mem_of_dvd hea he) ?_
    have hf := TauCeti.isFiniteLength_quotient_lsmul (K := K₁)
      (LinearMap.range ((Algebra.linearMap R E).restrictScalars Λ)) a ha0
    rw [← Module.length_ne_top_iff, ← TauCeti.length_quotient_lsmul_congr
      (LinearEquiv.ofInjective ((Algebra.linearMap R E).restrictScalars Λ)
        Subtype.val_injective) a, Module.length_ne_top_iff] at hf
    exact (isFiniteLength_iff_isNoetherian_isArtinian.mp hf).1
  have hnf : ¬ IsField R := fun hf ↦ hR <| by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    rcases R.mem_or_inv_mem x with hx | hx
    · exact hx
    · rcases eq_or_ne x 0 with rfl | hx0
      · exact R.zero_mem
      obtain ⟨⟨y, hy⟩, hxy⟩ := hf.mul_inv_cancel (a := ⟨x⁻¹, hx⟩)
        fun h ↦ hx0 (inv_eq_zero.mp (congrArg Subtype.val h))
      have := congrArg Subtype.val hxy
      have : y = x := by
        simpa [inv_mul_eq_iff_eq_mul₀ hx0] using this
      exact this ▸ hy
  have h : IsDiscreteValuationRing R ↔ ValuationRing R :=
    (IsDiscreteValuationRing.TFAE R hnf).out 1 2
  exact h.mpr inferInstance

/-- Variant of `isDiscreteValuationRing_of_krullDimLE_one` where the extension is finite over a
subfield `F`, the fraction field of a subring `D` of `Λ`. -/
theorem isDiscreteValuationRing_of_krullDimLE_one' {D F Λ E : Type*} [CommRing D] [IsDomain D]
    [Field F] [Algebra D F] [IsFractionRing D F] [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ]
    [Ring.KrullDimLE 1 Λ] [Field E] [Algebra F E] [Module.Finite F E] [Algebra Λ E]
    [FaithfulSMul Λ E] (i : D →+* Λ)
    (hi : ∀ d, algebraMap Λ E (i d) = algebraMap F E (algebraMap D F d))
    (R : ValuationSubring E) (hR : R ≠ ⊤) (h : ∀ a, algebraMap Λ E a ∈ R) :
    IsDiscreteValuationRing R := by
  let K₁ := FractionRing Λ
  let : Algebra K₁ E := FractionRing.liftAlgebra Λ E
  have : IsScalarTower Λ K₁ E := FractionRing.isScalarTower_liftAlgebra Λ E
  have hi' (d : D) : algebraMap K₁ E (algebraMap Λ K₁ (i d)) =
      algebraMap F E (algebraMap D F d) :=
    (IsScalarTower.algebraMap_apply Λ K₁ E _).symm.trans (hi d)
  have hiK : Function.Injective ((algebraMap Λ K₁).comp i) := fun a b h ↦
    IsFractionRing.injective D F ((algebraMap F E).injective (by
      rw [← hi', ← hi']; exact congrArg _ h))
  let : Algebra F K₁ := (IsFractionRing.lift hiK).toAlgebra
  have hF (d : D) : algebraMap F K₁ (algebraMap D F d) = algebraMap Λ K₁ (i d) :=
    IsFractionRing.lift_algebraMap hiK d
  have : IsScalarTower F K₁ E := .of_algebraMap_eq' <| by
    refine IsLocalization.ringHom_ext (nonZeroDivisors D) (RingHom.ext fun d ↦ ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hF, hi']
  have : Module.Finite K₁ E := Module.Finite.of_restrictScalars_finite F K₁ E
  exact isDiscreteValuationRing_of_krullDimLE_one (Λ := Λ) (K₁ := K₁) R hR h

/-- An element of a minimal prime `𝔓` over `(x)` has a multiple `s y ^ n ∈ (x)` of a power, with
`s ∉ 𝔓`. -/
theorem exists_mul_pow_mem_of_mem_minimalPrimes {C : Type*} [CommRing C] {I 𝔓 : Ideal C}
    (h𝔓 : 𝔓 ∈ I.minimalPrimes) {y : C} (hy : y ∈ 𝔓) : ∃ s ∉ 𝔓, ∃ n : ℕ, s * y ^ n ∈ I := by
  have := h𝔓.isPrime
  by_contra! H
  obtain ⟨𝔮, h𝔮, hI, hd⟩ := Ideal.exists_le_prime_disjoint I
    (𝔓.primeCompl ⊔ Submonoid.powers y) (Set.disjoint_left.mpr fun z hz hz' ↦ by
      obtain ⟨s, hs, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hz'
      exact H s hs n hz)
  have hle : 𝔮 ≤ 𝔓 := fun z hz ↦ by
    by_contra hz'
    exact Set.disjoint_left.mp hd hz (Submonoid.mem_sup_left hz')
  exact Set.disjoint_left.mp hd (h𝔓.2 ⟨h𝔮, hI⟩ hle hy)
    (Submonoid.mem_sup_right (Submonoid.mem_powers y))

section Main

variable {D F K : Type*} [CommRing D] [IsDomain D] [IsLocalRing D] [IsNoetherianRing D] [Field F]
  [Algebra D F] [IsFractionRing D F] [Field K] [Algebra F K] [Algebra D K] [IsScalarTower D F K]

omit [IsLocalRing D] in
/-- Finite level: let `D'` be a finitely generated `D`-subalgebra of `K`, `𝔓` a prime of its
integral closure minimal over a principal ideal, and `W` a valuation ring centered in `𝔓`. Then
`W ∩ E` is discrete for `E / F` finite and sufficiently large. -/
theorem exists_finset_isDiscreteValuationRing (D' : Subalgebra D K) (hD' : D'.FG)
    (hF : ∀ z ∈ D', z ∈ (algebraMap F K).range) (x : D') (hx0 : x ≠ 0)
    (𝔓 : Ideal (integralClosure D' K))
    (h𝔓 : 𝔓 ∈ (Ideal.span {algebraMap D' (integralClosure D' K) x}).minimalPrimes)
    (W : ValuationSubring K) (g : integralClosure D' K →+* W) (hg : ∀ z, (g z : K) = z)
    (hW : (IsLocalRing.maximalIdeal W).comap g = 𝔓) :
    ∃ t : Finset K, ∀ E : IntermediateField F K, FiniteDimensional F E → (t : Set K) ⊆ E →
      IsDiscreteValuationRing (W.comap (algebraMap E K)) := by
  classical
  have := h𝔓.isPrime
  have : Algebra.FiniteType D D' := (Subalgebra.fg_iff_finiteType D').mp hD'
  have : IsNoetherianRing D' := Algebra.FiniteType.isNoetherianRing D D'
  let C := integralClosure D' K
  obtain ⟨G, hG⟩ : (𝔓.comap (algebraMap D' C)).FG := IsNoetherian.noetherian _
  have hG' (y : G) : algebraMap D' C y ∈ 𝔓 := by
    have : (y : D') ∈ 𝔓.comap (algebraMap D' C) := hG ▸ Ideal.subset_span y.2
    exact this
  choose s hs n hn using fun y : G ↦ exists_mul_pow_mem_of_mem_minimalPrimes h𝔓 (hG' y)
  choose c hc using fun y : G ↦ Ideal.mem_span_singleton'.mp (hn y)
  let t : Finset K := Finset.univ.image (fun y ↦ (s y : K)) ∪ Finset.univ.image fun y ↦ (c y : K)
  have hst (y) : (s y : K) ∈ t := Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  have hct (y) : (c y : K) ∈ t := Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  refine ⟨t, fun E hE htE ↦ ?_⟩
  let D₂ : Subalgebra D' K := Algebra.adjoin D' (t : Set K)
  have htC : D₂ ≤ C := Algebra.adjoin_le (by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz <;>
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
      exact Subtype.property _)
  have : Algebra.FiniteType D' D₂ := Algebra.FiniteType.adjoin_of_finite t.finite_toSet
  have : IsNoetherianRing D₂ := Algebra.FiniteType.isNoetherianRing D' D₂
  have : Algebra.IsIntegral D' D₂ := ⟨fun z ↦
    (isIntegral_algHom_iff (D₂.val) Subtype.val_injective).mp (htC z.2)⟩
  let ι : D₂ →+* C := (Subalgebra.inclusion htC).toRingHom
  let 𝔭 : Ideal D₂ := 𝔓.comap ι
  let x₂ : D₂ := algebraMap D' D₂ x
  have hmin : 𝔭 ∈ (Ideal.span {x₂}).minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, fun 𝔮 ⟨h𝔮, hx𝔮⟩ hle ↦ ?_⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact h𝔓.le (Ideal.mem_span_singleton_self _)
    by_contra hnot
    refine (Ideal.IsIntegral.under_lt_under (R := D') (lt_of_le_not_ge hle hnot)).not_ge ?_
    change 𝔓.comap (algebraMap D' C) ≤ _
    rw [← hG, Ideal.span_le]
    intro y hy
    let s₂ : D₂ := ⟨s ⟨y, hy⟩, Algebra.subset_adjoin (hst _)⟩
    let c₂ : D₂ := ⟨c ⟨y, hy⟩, Algebra.subset_adjoin (hct _)⟩
    have h : s₂ * algebraMap D' D₂ y ^ n ⟨y, hy⟩ = c₂ * x₂ :=
      Subtype.ext (congrArg Subtype.val (hc ⟨y, hy⟩)).symm
    have h₁ : s₂ * algebraMap D' D₂ y ^ n ⟨y, hy⟩ ∈ 𝔮 :=
      h ▸ 𝔮.mul_mem_left _ (hx𝔮 (Ideal.mem_span_singleton_self _))
    exact h𝔮.mem_of_pow_mem _ ((h𝔮.mem_or_mem h₁).resolve_left fun h₂ ↦ hs ⟨y, hy⟩ (hle h₂))
  let Λ := Localization.AtPrime 𝔭
  have : Ring.KrullDimLE 1 Λ := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭 Λ]
    exact_mod_cast Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ 𝔭 hmin
  -- `D₂ ⊆ E`
  have hE₂ (z : D₂) : (z : K) ∈ E := by
    let E' : Subalgebra D' K :=
      { E.toSubalgebra.toSubsemiring with
        algebraMap_mem' := fun r ↦ by
          obtain ⟨a, ha⟩ := hF r r.2
          have h : algebraMap F K a ∈ E := E.algebraMap_mem a
          rw [ha] at h
          exact h }
    exact (Algebra.adjoin_le (S := E') htE) z.2
  let j : D₂ →+* E := D₂.val.toRingHom.codRestrict E.toSubring hE₂
  have hj : Function.Injective j := fun a b h ↦ by
    have h' : ((j a : E) : K) = j b := congrArg Subtype.val h
    exact Subtype.ext h'
  have hj𝔭 (y : 𝔭.primeCompl) : IsUnit (j y) := IsUnit.mk0 _ fun h ↦ y.2 <| by
    rw [(map_eq_zero_iff j hj).mp h]; exact 𝔭.zero_mem
  let l : Λ →+* E := IsLocalization.lift hj𝔭
  have hl (z) : l (algebraMap D₂ Λ z) = j z := IsLocalization.lift_eq _ _
  have hlinj : Function.Injective l := by
    rw [IsLocalization.lift_injective_iff]
    intro a b
    rw [hj.eq_iff, (IsLocalization.injective Λ 𝔭.primeCompl_le_nonZeroDivisors).eq_iff]
  let : Algebra Λ E := l.toAlgebra
  have : FaithfulSMul Λ E := (faithfulSMul_iff_algebraMap_injective _ _).mpr hlinj
  let i : D →+* Λ := ((algebraMap D₂ Λ).comp (algebraMap D' D₂)).comp (algebraMap D D')
  have hi (d : D) : l (i d) = algebraMap F E (algebraMap D F d) := by
    refine (hl _).trans (Subtype.ext ?_)
    exact IsScalarTower.algebraMap_apply D F K d
  have hxP : algebraMap D' C x ∈ 𝔓 := h𝔓.le (Ideal.mem_span_singleton_self _)
  refine isDiscreteValuationRing_of_krullDimLE_one' (Λ := Λ) i hi _ ?_ ?_
  · -- `x` is a nonunit of `W`
    intro htop
    have hx' : (⟨(x : K), hE₂ x₂⟩ : E)⁻¹ ∈ W.comap (algebraMap E K) := htop ▸ trivial
    have hx'' : (x : K)⁻¹ ∈ W := hx'
    have h₁ : g (algebraMap D' C x) ∈ IsLocalRing.maximalIdeal W := by
      rwa [← Ideal.mem_comap, hW]
    refine h₁ (.of_mul_eq_one ⟨_, hx''⟩ (Subtype.ext ?_))
    change (g (algebraMap D' C x) : K) * (x : K)⁻¹ = 1
    rw [hg]
    exact mul_inv_cancel₀ fun h ↦ hx0 (Subtype.ext h)
  · intro a
    obtain ⟨z, s', rfl⟩ := IsLocalization.exists_mk'_eq 𝔭.primeCompl a
    have hs' : IsUnit (g (ι s')) := by
      by_contra h
      have : ι s' ∈ (IsLocalRing.maximalIdeal W).comap g := h
      rw [hW] at this
      exact s'.2 this
    obtain ⟨u, hu⟩ := hs'.exists_right_inv
    have hu' : (s' : K) * u = 1 := by
      have := congrArg Subtype.val hu
      change (g (ι s') : K) * u = 1 at this
      rwa [hg] at this
    have hval : ((l (IsLocalization.mk' Λ z s') : E) : K) = (z : K) * u := by
      have h₁ : l (IsLocalization.mk' Λ z s') * j s' = j z := by
        rw [← hl, ← hl, ← map_mul, IsLocalization.mk'_spec]
      have h₂ : ((l (IsLocalization.mk' Λ z s') : E) : K) * (s' : K) = z :=
        congrArg Subtype.val h₁
      rw [← h₂, mul_assoc, hu', mul_one]
    change ((l (IsLocalization.mk' Λ z s') : E) : K) ∈ W
    rw [hval]
    have hz : (z : K) ∈ W := hg (ι z) ▸ (g (ι z)).2
    exact W.mul_mem _ _ hz u.2

/-- **Domination by a valuation ring which is discrete at finite level.** Let `D` be a Noetherian
local domain which is not a field, `F` its fraction field, and `V` a valuation ring of an
extension `K` of `F` which dominates `D`. There is a valuation ring `W` of `K` which has the same
center as `V` on the integral closure of `D` in `K`, and such that `W ∩ E` is a discrete valuation
ring for all sufficiently large finite subextensions `E`. -/
theorem exists_valuationSubring_discrete (hD : ¬ IsField D) (V : ValuationSubring K)
    (gV : D →+* V) (hgV : ∀ d, (gV d : K) = algebraMap D K d) [IsLocalHom gV] :
    ∃ W : ValuationSubring K, (∀ z : K, IsIntegral D z → ∃ (hW : z ∈ W) (hV : z ∈ V),
        (⟨z, hW⟩ ∈ IsLocalRing.maximalIdeal W ↔ ⟨z, hV⟩ ∈ IsLocalRing.maximalIdeal V)) ∧
      ∃ t : Finset K, ∀ E : IntermediateField F K, FiniteDimensional F E → (t : Set K) ⊆ E →
        IsDiscreteValuationRing (W.comap (algebraMap E K)) := by
  classical
  have hinj : Function.Injective (algebraMap D K) := by
    rw [IsScalarTower.algebraMap_eq D F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective D F)
  obtain ⟨G, hG⟩ : (IsLocalRing.maximalIdeal D).FG := IsNoetherian.noetherian _
  have hGm : ∀ y ∈ G, y ∈ IsLocalRing.maximalIdeal D := fun y hy ↦ hG ▸ Ideal.subset_span hy
  have hne : ∃ y ∈ G, y ≠ 0 := by
    by_contra! h
    refine hD (IsLocalRing.isField_iff_maximalIdeal_eq.mpr ?_)
    rw [← hG, Ideal.span_eq_bot]
    exact h
  obtain ⟨y₀, hy₀, hy₀0⟩ := hne
  obtain ⟨x, hxG, hx⟩ := G.exists_max_image (fun y ↦ V.valuation (algebraMap D K y)) ⟨y₀, hy₀⟩
  have hx0 : algebraMap D K x ≠ 0 := by
    intro h
    have := hx y₀ hy₀
    simp only [h, map_zero, le_zero_iff, map_eq_zero] at this
    exact hy₀0 (hinj (this.trans (map_zero _).symm))
  let S : Finset K := G.image fun y ↦ algebraMap D K y / algebraMap D K x
  let D' : Subalgebra D K := Algebra.adjoin D (S : Set K)
  have hDV (d : D) : algebraMap D K d ∈ V := hgV d ▸ (gV d).2
  have hD'V (z : D') : (z : K) ∈ V := by
    let V' : Subalgebra D K :=
      { V.toSubring.toSubsemiring with algebraMap_mem' := hDV }
    refine (Algebra.adjoin_le (S := V') ?_) z.2
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    change _ ∈ V
    rw [← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hx y hy) zero_le
  have hint {R : Type _} [CommRing R] (φ : R →+* K) (hφ : ∀ r, φ r ∈ V) {z : K}
      (hz : φ.IsIntegralElem z) : z ∈ V := by
    have : IsIntegral V z := RingHom.IsIntegralElem.of_comp (f := φ.codRestrict V.toSubring hφ) hz
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact y.2
  let C := integralClosure D' K
  have hCV (z : C) : (z : K) ∈ V := hint (algebraMap D' K) hD'V z.2
  let gC : C →+* V := C.val.toRingHom.codRestrict V.toSubring hCV
  let 𝔐 := (IsLocalRing.maximalIdeal V).comap gC
  let x' : D' := algebraMap D D' x
  have hx𝔐 : algebraMap D' C x' ∈ 𝔐 := by
    have h : gV x ∈ IsLocalRing.maximalIdeal V := fun hu ↦ hGm x hxG (isUnit_of_map_unit gV x hu)
    have h' : gC (algebraMap D' C x') = gV x := Subtype.ext (hgV x).symm
    rw [Ideal.mem_comap, h']
    exact h
  obtain ⟨𝔓, h𝔓, h𝔓𝔐⟩ := Ideal.exists_minimalPrimes_le
    (I := Ideal.span {algebraMap D' C x'}) (J := 𝔐)
    ((Ideal.span_singleton_le_iff_mem _).mpr hx𝔐)
  have := h𝔓.isPrime
  obtain ⟨W, g, hg, hgW⟩ := exists_valuationSubring_comap C.val.toRingHom 𝔓 (fun z hz ↦ by
    have : z = 0 := Subtype.ext hz
    exact this ▸ 𝔓.zero_mem)
  refine ⟨W, fun z hz ↦ ?_, exists_finset_isDiscreteValuationRing (F := F) D' ⟨S, rfl⟩ ?_ x'
    (fun h ↦ hx0 (congrArg Subtype.val h)) 𝔓 h𝔓 W g hg hgW⟩
  · -- both centers on the integral closure `B` of `D` are the same maximal ideal
    let B := integralClosure D K
    let ι : B →+* C := B.val.toRingHom.codRestrict C.toSubring fun b ↦ b.2.tower_top
    have hx𝔓 : algebraMap D' C x' ∈ 𝔓 := h𝔓.le (Ideal.mem_span_singleton_self _)
    have hle : IsLocalRing.maximalIdeal D ≤ (𝔓.comap ι).under D := by
      rw [← hG, Ideal.span_le]
      intro y hy
      let y' : D' := ⟨_, Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)⟩
      have : ι (algebraMap D B y) = algebraMap D' C y' * algebraMap D' C x' :=
        Subtype.ext (div_mul_cancel₀ _ hx0).symm
      change ι (algebraMap D B y) ∈ 𝔓
      rw [this]
      exact 𝔓.mul_mem_left _ hx𝔓
    have hmax : (𝔓.comap ι).IsMaximal := by
      refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := D) _ ?_
      rw [← (IsLocalRing.maximalIdeal.isMaximal D).eq_of_le
        (Ideal.IsPrime.ne_top inferInstance) hle]
      exact IsLocalRing.maximalIdeal.isMaximal D
    have heq : 𝔓.comap ι = 𝔐.comap ι :=
      hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) (Ideal.comap_mono h𝔓𝔐)
    let b : B := ⟨z, hz⟩
    have hzW : ((g (ι b) : W) : K) = z := hg _
    refine ⟨hzW ▸ (g (ι b)).2, hCV (ι b), ?_⟩
    have h₁ : (⟨z, hzW ▸ (g (ι b)).2⟩ : W) = g (ι b) := Subtype.ext hzW.symm
    rw [h₁, ← Ideal.mem_comap, hgW]
    exact SetLike.ext_iff.mp heq b
  · intro z hz
    let F' : Subalgebra D K :=
      { (algebraMap F K).range.toSubsemiring with
        algebraMap_mem' := fun d ↦ ⟨algebraMap D F d,
            (IsScalarTower.algebraMap_apply D F K d).symm⟩ }
    refine (Algebra.adjoin_le (S := F') ?_) hz
    intro z hz
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨algebraMap D F y / algebraMap D F x, by
      rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]⟩

end Main

end SectionConjecture.Standard.CoverSpecialization
