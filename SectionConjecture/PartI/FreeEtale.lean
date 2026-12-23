import SectionConjecture.PartI.FreeCover
import SectionConjecture.PartI.ChartDerivation
import SectionConjecture.PartI.DerivationLifts
import SectionConjecture.PartI.Horizontal
import SectionConjecture.PartI.SeparatingDerivations
import SectionConjecture.Ported.WeilCurves.ConstantExtension.Basic

/-!
# Free actions give étale normalizations

The étaleness step in the geometric comparison of Corollary 9.4 (`cor:full`).
A finite group acting freely on the closed points of the normalization makes it
étale over every affine chart of the base curve. To descend it, take the
derivations in the directions of a transcendence basis of the new constants.
They preserve the two charts and all places of the cover. The horizontal
functions are algebraic over the original function field, and evaluation on finite-dimensional
Riemann–Roch spaces shows that they generate the covering field over the new constants.
-/

namespace SectionConjecture

open Polynomial in
/-- If a finite group acts on `S` with invariants `A`, and each nontrivial element moves
some function not vanishing at `Q` to one vanishing at `Q`, for every maximal ideal `Q`,
then `S/A` is unramified. Used for the free action in Corollary 9.4 (`cor:full`). -/
theorem formallyUnramified_of_separating {A S G : Type*} [CommRing A] [CommRing S]
    [Algebra A S] [Group G] [Finite G] [MulSemiringAction G S]
    (hinv : ∀ b : S, (∀ g : G, g • b = b) → ∃ a : A, algebraMap A S a = b)
    (h : ∀ Q : Ideal S, Q.IsMaximal → ∀ g : G, g ≠ 1 → ∃ e, e ∉ Q ∧ g • e ∈ Q) :
    Algebra.FormallyUnramified A S := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let D : Derivation A S (KaehlerDifferential A S) := KaehlerDifferential.D A S
  have hkill (Q : Ideal S) (hQ : Q.IsMaximal) (x : S) (hx : x ∉ Q)
      (hxQ : ∀ g : G, g ≠ 1 → g • x ∈ Q) : ∃ r, r ∉ Q ∧ r • D x = 0 := by
    have : Q.IsPrime := hQ.isPrime
    let R : S[X] := ∏ g ∈ Finset.univ.erase (1 : G), (X - C (g • x))
    let P : S[X] := ∏ g : G, (X - C (g • x))
    have hPR : P = (X - C x) * R := by
      have h₁ : (X - C ((1 : G) • x) : S[X]) * R = P :=
        Finset.mul_prod_erase Finset.univ (fun g : G ↦ (X - C (g • x) : S[X]))
          (Finset.mem_univ (1 : G))
      rw [← h₁, one_smul]
    have hfix (n : ℕ) (g : G) : g • P.coeff n = P.coeff n := by
      let φ : S →+* S := MulSemiringAction.toRingHom G S g
      have hmap : P.map φ = P := by
        change (∏ k : G, (X - C (k • x) : S[X])).map φ = _
        rw [Polynomial.map_prod]
        refine (Finset.prod_congr rfl fun k _ ↦ ?_).trans
          (Equiv.prod_comp (Equiv.mulLeft g) fun k : G ↦ (X - C (k • x) : S[X]))
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        change (X - C (g • k • x) : S[X]) = X - C ((g * k) • x)
        rw [mul_smul]
      calc g • P.coeff n = (P.map φ).coeff n := (Polynomial.coeff_map φ n).symm
        _ = P.coeff n := by rw [hmap]
    obtain ⟨p, hp⟩ := (mem_lifts (f := algebraMap A S) P).mp
      ((lifts_iff_coeff_lifts P).mpr fun n ↦ hinv _ (hfix n))
    have hPx : P.eval x = 0 := by
      rw [hPR, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
    have hd : (derivative P).eval x = R.eval x := by
      rw [hPR, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
        one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
    have hpx : aeval x p = 0 := by
      rw [← eval_map_algebraMap, hp]
      exact hPx
    have hpd : aeval x (derivative p) = R.eval x := by
      rw [← eval_map_algebraMap, ← derivative_map, hp]
      exact hd
    refine ⟨R.eval x, ?_, ?_⟩
    · change ¬ ((∏ g ∈ Finset.univ.erase (1 : G), (X - C (g • x) : S[X])).eval x ∈ Q)
      rw [eval_prod]
      refine Ideal.mem_primeCompl_iff.mp (Q.primeCompl.prod_mem fun g hg ↦ ?_)
      rw [eval_sub, eval_X, eval_C]
      refine Ideal.mem_primeCompl_iff.mpr fun h' ↦ hx ?_
      have h₂ := Q.add_mem h' (hxQ g (Finset.ne_of_mem_erase hg))
      rwa [sub_add_cancel] at h₂
    · have h₃ := congrArg D hpx
      rw [Derivation.map_aeval, map_zero, hpd] at h₃
      exact h₃
  have hD (s : S) : D s = 0 := by
    let I : Ideal S :=
      LinearMap.ker (LinearMap.toSpanSingleton S (KaehlerDifferential A S) (D s))
    have hI (r : S) : r ∈ I ↔ r • D s = 0 := LinearMap.mem_ker
    by_contra hs
    have hItop : I ≠ ⊤ := fun ht ↦ hs (by
      have h₁ : (1 : S) • D s = 0 := (hI 1).mp (by rw [ht]; exact Submodule.mem_top)
      rwa [one_smul] at h₁)
    obtain ⟨Q, hQ, hIQ⟩ := Ideal.exists_le_maximal I hItop
    have : Q.IsPrime := hQ.isPrime
    have hmul {a b : S} (ha : a ∉ Q) (hb : b ∉ Q) : a * b ∉ Q :=
      fun h' ↦ (hQ.isPrime.mem_or_mem h').elim ha hb
    obtain ⟨e, he, heg⟩ : ∃ e, e ∉ Q ∧ ∀ g : G, g ≠ 1 → g • e ∈ Q := by
      choose! f hfQ hfg using h Q hQ
      refine ⟨∏ g ∈ Finset.univ.erase (1 : G), f g, ?_, fun g hg ↦ ?_⟩
      · exact Ideal.mem_primeCompl_iff.mp (Q.primeCompl.prod_mem fun g hg ↦
          Ideal.mem_primeCompl_iff.mpr (hfQ g (Finset.ne_of_mem_erase hg)))
      · rw [← Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩),
          smul_mul']
        exact Q.mul_mem_right _ (hfg g hg)
    have hgood (y : S) (hy : y ∉ Q) : ∃ r, r ∉ Q ∧ r • D y = 0 := by
      obtain ⟨r₁, hr₁, h₁⟩ := hkill Q hQ e he heg
      obtain ⟨r₂, hr₂, h₂⟩ := hkill Q hQ (y * e) (hmul hy he) fun g hg ↦ by
        rw [smul_mul']
        exact Q.mul_mem_left _ (heg g hg)
      refine ⟨r₁ * r₂ * e, hmul (hmul hr₁ hr₂) he, ?_⟩
      rw [Derivation.leibniz] at h₂
      calc (r₁ * r₂ * e) • D y =
            r₁ • (r₂ • (y • D e + e • D y)) - (r₂ * y) • (r₁ • D e) := by module
        _ = 0 := by rw [h₂, h₁, smul_zero, smul_zero, sub_zero]
    obtain ⟨r, hr, h'⟩ : ∃ r, r ∉ Q ∧ r • D s = 0 := by
      by_cases hsQ : s ∈ Q
      · obtain ⟨r, hr, h'⟩ := hgood (s + 1) fun h₁ ↦ hQ.ne_top
          ((Ideal.eq_top_iff_one Q).mpr (by
            have h₂ := Q.sub_mem h₁ hsQ
            rwa [add_sub_cancel_left] at h₂))
        refine ⟨r, hr, ?_⟩
        rwa [map_add, Derivation.map_one_eq_zero, add_zero] at h'
      · exact hgood s hsQ
    exact hr (hIQ ((hI r).mpr h'))
  have hspan : Submodule.span S (Set.range D) = ⊥ := by
    refine Submodule.span_eq_bot.mpr ?_
    rintro _ ⟨y, rfl⟩
    exact hD y
  have htop : (⊤ : Submodule S (KaehlerDifferential A S)) = ⊥ :=
    (KaehlerDifferential.span_range_derivation A S).symm.trans hspan
  have hall (z : KaehlerDifferential A S) : z = 0 := by
    have hz : z ∈ (⊤ : Submodule S (KaehlerDifferential A S)) := Submodule.mem_top
    rwa [htop, Submodule.mem_bot] at hz
  exact ⟨⟨fun x y ↦ (hall x).trans (hall y).symm⟩⟩

open _root_.ValuationSubring IsDedekindDomain
open scoped Pointwise

/-- Freeness on valuation subrings separates each point of a Dedekind model from its
translates. This is how Corollary 9.4 (`cor:full`) uses trivial geometric stabilizers. -/
theorem exists_separating_of_free_action {G C S N : Type*} [Group G] [Field C] [Field N]
    [Algebra C N] [MulSemiringAction G N] [CommRing S] [IsDedekindDomain S] [Algebra S N]
    [IsFractionRing S N] [MulSemiringAction G S]
    (hsmul : ∀ (g : G) (s : S), algebraMap S N (g • s) = g • algebraMap S N s)
    (hS : ¬ IsField S) (hC : ∀ c : C, ∃ s : S, algebraMap S N s = algebraMap C N c)
    (hfree : ∀ V : ValuationSubring N, V ≠ ⊤ → (∀ c : C, algebraMap C N c ∈ V) →
      ∀ g : G, g • V = V → g = 1)
    (Q : Ideal S) (hQ : Q.IsMaximal) (g : G) (hg : g ≠ 1) :
    ∃ e, e ∉ Q ∧ g • e ∈ Q := by
  by_contra hcon
  have hno (e : S) (he : e ∉ Q) : g • e ∉ Q := fun h' ↦ hcon ⟨e, he, h'⟩
  let v : HeightOneSpectrum S :=
    ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ hS⟩
  let V : ValuationSubring N := HeightOneSpectrum.valuationSubringAtPrime N v
  have hV : V ≠ ⊤ := WeilCurves.FunctionField.valuationSubringAtPrime_ne_top v
  have hSV (s : S) : algebraMap S N s ∈ V :=
    WeilCurves.FunctionField.algebraMap_mem_valuationSubringAtPrime v s
  have hSW (s : S) : algebraMap S N s ∈ g⁻¹ • V := by
    rw [mem_inv_pointwise_smul_iff, ← hsmul]
    exact hSV _
  have hW : g⁻¹ • V ≠ ⊤ := by
    intro ht
    refine hV (eq_top_iff.mpr fun x _ ↦ ?_)
    have hx : g⁻¹ • x ∈ g⁻¹ • V := by rw [ht]; trivial
    exact (smul_mem_pointwise_smul_iff (g := g⁻¹) (x := x) (S := V)).mp hx
  have hv : WeilCurves.FunctionField.heightOneBelow V hV hSV = v :=
    WeilCurves.FunctionField.heightOneBelow_valuationSubringAtPrime v
  have hvmem (s : S) : algebraMap S N s ∈ V.nonunits ↔ s ∈ Q := by
    have h := WeilCurves.FunctionField.mem_heightOneBelow
      (O := V) (hO := hV) (hR := hSV) (r := s)
    rw [hv] at h
    exact h.symm
  have hnon (s : S) :
      algebraMap S N s ∈ (g⁻¹ • V).nonunits ↔ algebraMap S N (g • s) ∈ V.nonunits := by
    rw [mem_nonunits_iff_or, mem_nonunits_iff_or, mem_inv_pointwise_smul_iff,
      smul_inv'', hsmul, smul_eq_zero_iff_eq]
  let w := WeilCurves.FunctionField.heightOneBelow (g⁻¹ • V) hW hSW
  have hle : w.asIdeal ≤ Q := by
    intro s hs
    by_contra hsQ
    exact hno s hsQ ((hvmem _).mp ((hnon s).mp
      (WeilCurves.FunctionField.mem_heightOneBelow.mp hs)))
  have hwv : w = v := HeightOneSpectrum.ext (w.isMaximal.eq_of_le hQ.ne_top hle)
  have hstab : g⁻¹ • V = V :=
    (WeilCurves.FunctionField.valuationSubringAtPrime_heightOneBelow
      (g⁻¹ • V) hW hSW).symm.trans
      (congrArg (fun u ↦ HeightOneSpectrum.valuationSubringAtPrime N u) hwv)
  refine hg (inv_eq_one.mp (hfree V hV (fun c ↦ ?_) g⁻¹ hstab))
  obtain ⟨s, hs⟩ := hC c
  rw [← hs]
  exact hSV s

/-- The normalization in a free Galois cover is étale over a Dedekind chart containing
its constants, as used in Corollary 9.4 (`cor:full`). -/
theorem etale_integralClosure_of_free_action {C B N A : Type*} [Field C] [Field B] [Field N]
    [Algebra B N] [Algebra C N] [FiniteDimensional B N] [IsGalois B N]
    [CommRing A] [IsDedekindDomain A] [Algebra A B] [IsFractionRing A B]
    [Algebra A N] [IsScalarTower A B N] (hA : ¬ IsField A)
    (hC : ∀ c : C, ∃ a : A, algebraMap A N a = algebraMap C N c)
    (hfree : ∀ V : ValuationSubring N, V ≠ ⊤ → (∀ c : C, algebraMap C N c ∈ V) →
      ∀ g : Gal(N/B), g • V = V → g = 1) :
    Algebra.Etale A (integralClosure A N) := by
  let S := integralClosure A N
  let G := Gal(N/B)
  let : IsDedekindDomain S := integralClosure.isDedekindDomain A B N
  let : IsFractionRing S N := integralClosure.isFractionRing_of_finite_extension B N
  let : Module.Finite A S := IsIntegralClosure.finite A B N S
  let : SMulCommClass G A N :=
    ⟨fun g a x ↦ (g.restrictScalars A).toLinearEquiv.map_smul a x⟩
  let : IsGaloisGroup G A S := IsGaloisGroup.of_isFractionRing G A S B N
  have hinj : Function.Injective (algebraMap A S) := by
    have hinjN : Function.Injective (algebraMap A N) := by
      rw [IsScalarTower.algebraMap_eq A B N]
      exact (algebraMap B N).injective.comp (IsFractionRing.injective A B)
    intro a b hab
    exact hinjN (congrArg Subtype.val hab)
  have hS : ¬ IsField S := fun h ↦ hA (isField_of_isIntegral_of_isField hinj h)
  have hCS (c : C) : ∃ s : S, algebraMap S N s = algebraMap C N c := by
    obtain ⟨a, ha⟩ := hC c
    refine ⟨algebraMap A S a, ?_⟩
    rwa [← IsScalarTower.algebraMap_apply]
  have : Algebra.FormallyUnramified A S :=
    formallyUnramified_of_separating (G := G)
      (Algebra.IsInvariant.isInvariant (A := A) (B := S) (G := G))
      (exists_separating_of_free_action (C := C) (N := N) (S := S)
        (G := G) (fun _ _ ↦ rfl) hS hCS hfree)
  have : Module.IsTorsionFree A S := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Algebra.FinitePresentation A S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

local instance chartRingExtensionAlgebra {C T : Type} [Field C] [Field T]
    [Algebra C T] (B : IntermediateField C T) (N : IntermediateField B T) (t : B) :
    Algebra (WeilCurves.FunctionField.chartRing C t) N :=
  Subalgebra.toAlgebra (WeilCurves.FunctionField.chartRing C t)

/-- The integral closure of `A` in `N` is an étale `A`-algebra. -/
abbrev EtaleNormalization (A N : Type*) [CommRing A] [Field N] [Algebra A N] : Prop :=
  Algebra.Etale A (integralClosure A N)

/-- The normalization of every affine chart of the geometric curve in an everywhere
free Galois cover is étale, as used in Corollary 9.4 (`cor:full`). -/
theorem etale_charts_of_free_action {C T : Type} [Field C] [CharZero C] [Field T]
    [Algebra C T] (B : IntermediateField C T) (hB : IsCurveFunctionField C B)
    (N : IntermediateField B T) [FiniteDimensional B N] [IsGalois B N]
    (hfree : ∀ V : ValuationSubring N, V ≠ ⊤ → (∀ c : C, algebraMap C N c ∈ V) →
      ∀ g : Gal(N/B), g • V = V → g = 1)
    (t : B) (ht : Transcendental C t) :
    EtaleNormalization (WeilCurves.FunctionField.chartRing C t) N := by
  have : WeilCurves.FunctionField.IsFunctionField C B := hB.isFunctionField
  have : Fact (Transcendental C t) := ⟨ht⟩
  have : IsScalarTower (WeilCurves.FunctionField.chartRing C t) B N :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine etale_integralClosure_of_free_action (C := C) (B := B) (N := N)
    (A := WeilCurves.FunctionField.chartRing C t) ?_ ?_ hfree
  swap
  · intro c
    exact ⟨⟨algebraMap C B c, WeilCurves.FunctionField.algebraMap_mem_chartRing t c⟩, rfl⟩
  intro hf
  obtain ⟨y, hy⟩ := hf.mul_inv_cancel
    (a := (⟨t, WeilCurves.FunctionField.self_mem_chartRing C t⟩ :
      WeilCurves.FunctionField.chartRing C t))
    fun h0 ↦ WeilCurves.FunctionField.ne_zero_of_transcendental ht (congrArg Subtype.val h0)
  have hy' : t * y.val = 1 := congrArg Subtype.val hy
  apply WeilCurves.FunctionField.inv_notMem_chartRing ht
  rw [inv_eq_of_mul_eq_one_right hy']
  exact y.property

/-- A parameter for the two affine charts in Corollary 9.4 (`cor:full`) can be
taken in the original function field. Otherwise the compositum is constant. -/
theorem exists_parameter_of_adjoin {E C T : Type} [Field E] [Field C] [Field T]
    [Algebra C T] [Algebra E T] (B : IntermediateField C T)
    (hb : B = IntermediateField.adjoin C (Set.range (algebraMap E T)))
    (hB : IsCurveFunctionField C B) :
    ∃ t : B, Transcendental C t ∧ (t : T) ∈ Set.range (algebraMap E T) := by
  by_contra! h
  have hbot : B ≤ ⊥ := by
    conv_lhs => rw [hb]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hxB : x ∈ B := hb.symm ▸ IntermediateField.subset_adjoin C _ hx
    let t : B := ⟨x, hxB⟩
    have ha : IsAlgebraic C t := by
      by_contra ht
      exact h t ht hx
    obtain ⟨c, hc⟩ := hB.algClosed _ ha
    exact IntermediateField.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨t, ht, _⟩ := hB.isFunctionField.exists_finite
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hbot t.property)
  exact ht ((show algebraMap C B c = t from Subtype.ext hc) ▸ isAlgebraic_algebraMap c)

private theorem cover_le_of_integral_aux {B T : Type} [Field B] [Field T]
    [Algebra B T] (N : IntermediateField B T) [FiniteDimensional B N]
    (R : Type) [CommRing R] [IsDomain R] [Algebra R B] [Algebra R N]
    [IsScalarTower R B N] [IsFractionRing R B] (S : Subfield T)
    (h : ∀ x : N, IsIntegral R x → (x : T) ∈ S) : N.toSubfield ≤ S := by
  let A := integralClosure R N
  have : IsFractionRing A N := integralClosure.isFractionRing_of_finite_extension B N
  intro x hx
  obtain ⟨a, b, _, he⟩ := IsFractionRing.div_surjective A (⟨x, hx⟩ : N)
  have he' : x = (a.val : T) / (b.val : T) := by
    have he'' := congrArg (algebraMap N T) he
    rw [map_div₀] at he''
    exact he''.symm
  rw [he']
  exact S.div_mem (h _ a.property) (h _ b.property)

open WeilCurves.FunctionField (chartRing) in
/-- Containment in a subfield can be checked on the normalization of a single
chart, since its fraction field is the covering field. -/
theorem cover_le_of_integral_elements {C T : Type} [Field C] [CharZero C] [Field T]
    [Algebra C T] (B : IntermediateField C T) (hB : IsCurveFunctionField C B)
    (N : IntermediateField B T) [FiniteDimensional B N] {t : B} (ht : Transcendental C t)
    (S : Subfield T) (h : ∀ x : N, IsIntegral (chartRing C t) x → (x : T) ∈ S) :
    N.toSubfield ≤ S := by
  have : WeilCurves.FunctionField.IsFunctionField C B := hB.isFunctionField
  have : Fact (Transcendental C t) := ⟨ht⟩
  have : IsScalarTower (chartRing C t) B N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact cover_le_of_integral_aux N (chartRing C t) S h

/-- A derivation preserving a Dedekind chart preserves every place of an étale
normalization that contains the chart. Used in Corollary 9.4 (`cor:full`). -/
theorem derivation_mem_valuationSubring_of_etaleNormalization {R A N : Type*} (B : Type*)
    [CommRing R] [Field B] [Field N] [Algebra B N] [FiniteDimensional B N] [IsGalois B N]
    [CommRing A] [IsDedekindDomain A] [Algebra A B] [IsFractionRing A B]
    [Algebra A N] [IsScalarTower A B N] [Algebra R N]
    (he : EtaleNormalization A N) (D : Derivation R N N)
    (hD : ∀ a : A, D (algebraMap A N a) ∈ Set.range (algebraMap A N))
    (V : ValuationSubring N) (hAV : ∀ a : A, algebraMap A N a ∈ V) {x : N} (hx : x ∈ V) :
    D x ∈ V := by
  let S := integralClosure A N
  have : IsDedekindDomain S := integralClosure.isDedekindDomain A B N
  have : IsFractionRing S N := integralClosure.isFractionRing_of_finite_extension B N
  have : Algebra.Etale A S := he
  have : Algebra.FormallyUnramified A S := inferInstance
  have : IsIntegrallyClosedIn V.toSubring N := inferInstanceAs (IsIntegrallyClosedIn V N)
  have hle : (integralClosure A N).toSubring ≤ V.toSubring :=
    Subring.integralClosure_le_iff.mpr hAV
  have hSV (s : S) : algebraMap S N s ∈ V := hle s.property
  have hDS (s : S) : D (algebraMap S N s) ∈ Set.range (algebraMap S N) := by
    refine derivation_mem_range_of_formallyUnramified (A := A) D (fun a ↦ ?_) s
    obtain ⟨b, hb⟩ := hD a
    exact ⟨algebraMap A S b, (IsScalarTower.algebraMap_apply A S N b).symm.trans hb⟩
  exact derivation_mem_valuationSubring_of_dedekind D hDS V hSV hx

open WeilCurves.FunctionField (chartRing) in
/-- **One étale chart.** If the normalization of the chart of `u` in `N` is étale, a
derivation preserving the chart preserves every place of `N` over `C` at which `u` is
regular. Used in Corollary 9.4 (`cor:full`). -/
theorem derivation_mem_valuationSubring_of_etale_chart {C T : Type} [Field C] [CharZero C]
    [Field T] [Algebra C T] (B : IntermediateField C T) (hB : IsCurveFunctionField C B)
    (N : IntermediateField B T) [FiniteDimensional B N] [IsGalois B N]
    {u : B} (hu : Transcendental C u) (he : EtaleNormalization (chartRing C u) N)
    (D : Derivation ℤ N N)
    (hD : ∀ b ∈ chartRing C u, ∃ b' ∈ chartRing C u,
      D (algebraMap B N b) = algebraMap B N b')
    (V : ValuationSubring N) (hV : ∀ c : C, algebraMap C N c ∈ V)
    (huV : algebraMap B N u ∈ V) {x : N} (hx : x ∈ V) : D x ∈ V := by
  have : WeilCurves.FunctionField.IsFunctionField C B := hB.isFunctionField
  have : Fact (Transcendental C u) := ⟨hu⟩
  have : IsScalarTower (chartRing C u) B N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine derivation_mem_valuationSubring_of_etaleNormalization (A := chartRing C u) B he D
    (fun a ↦ ?_) V (fun a ↦ ?_) hx
  · obtain ⟨b, hb, h⟩ := hD a a.property
    exact ⟨⟨b, hb⟩, h.symm⟩
  · have h : (a : B) ∈ V.comap (algebraMap B N) :=
      WeilCurves.FunctionField.mem_of_mem_chartRing (V.comap (algebraMap B N))
        (fun c ↦ ValuationSubring.mem_comap.mpr
          (show algebraMap B N (algebraMap C B c) ∈ V from hV c))
        (ValuationSubring.mem_comap.mpr huV) a.property
    exact ValuationSubring.mem_comap.mp h

open WeilCurves.FunctionField (chartRing) in
/-- **Derivations preserve the places of an étale cover**, for the descent in Corollary 9.4
(`cor:full`). Suppose the normalizations in `N` of the charts of `t` and `t⁻¹` are étale.
A derivation of `N` preserving both chart rings preserves every valuation subring of `N`
that contains the constants, since `t` or `t⁻¹` is regular there. -/
theorem derivation_mem_valuationSubring_of_etale_charts {C T : Type} [Field C] [CharZero C]
    [Field T] [Algebra C T] (B : IntermediateField C T) (hB : IsCurveFunctionField C B)
    (N : IntermediateField B T) [FiniteDimensional B N] [IsGalois B N]
    {t : B} (ht : Transcendental C t)
    (hf : EtaleNormalization (chartRing C t) N)
    (hi : EtaleNormalization (chartRing C t⁻¹) N)
    (D : Derivation ℤ N N)
    (hD : ∀ b ∈ chartRing C t, ∃ b' ∈ chartRing C t,
      D (algebraMap B N b) = algebraMap B N b')
    (hD' : ∀ b ∈ chartRing C t⁻¹, ∃ b' ∈ chartRing C t⁻¹,
      D (algebraMap B N b) = algebraMap B N b')
    (V : ValuationSubring N) (hV : ∀ c : C, algebraMap C N c ∈ V) {x : N} (hx : x ∈ V) :
    D x ∈ V := by
  rcases V.mem_or_inv_mem (algebraMap B N t) with h | h
  · exact derivation_mem_valuationSubring_of_etale_chart B hB N ht hf D hD V hV h hx
  · exact derivation_mem_valuationSubring_of_etale_chart B hB N
      (WeilCurves.FunctionField.transcendental_inv ht) hi D hD' V hV
      (by rwa [map_inv₀]) hx

open WeilCurves.FunctionField (chartRing) in
/-- If the coefficient derivations preserve both base charts and separate the
elements transcendental over the old function field, the covering field is
generated by elements algebraic over that field and the new constants.
This is the descent step in Corollary 9.4 (`cor:full`). -/
theorem mem_compositum_of_etale_derivations {E C T : Type}
    [Field E] [Field C] [CharZero C] [IsAlgClosed C] [Field T] [Algebra C T] [Algebra E T]
    (B : IntermediateField C T) (hB : IsCurveFunctionField C B)
    (N : IntermediateField B T) [FiniteDimensional B N] [IsGalois B N]
    (t : B) (ht : Transcendental C t)
    (hf : EtaleNormalization (chartRing C t) N)
    (hi : EtaleNormalization (chartRing C t⁻¹) N)
    {ι : Type} (D : ι → Derivation ℤ N N)
    (hker : ∀ x : N, (∀ j, D j x = 0) → (x : T) ∈ algebraicClosure E T)
    (hz : Transcendental C (algebraMap B N t)) (hDz : ∀ j, D j (algebraMap B N t) = 0)
    (hD : ∀ j, ∀ b ∈ chartRing C t, ∃ b' ∈ chartRing C t,
      D j (algebraMap B N b) = algebraMap B N b')
    (hD' : ∀ j, ∀ b ∈ chartRing C t⁻¹, ∃ b' ∈ chartRing C t⁻¹,
      D j (algebraMap B N b) = algebraMap B N b')
    (x : N) : (x : T) ∈ (algebraicClosure E T).toSubfield ⊔ (algebraMap C T).fieldRange := by
  have : WeilCurves.FunctionField.IsFunctionField C B := hB.isFunctionField
  have : WeilCurves.FunctionField.IsFunctionField C N :=
    WeilCurves.FunctionField.IsFunctionField.of_finite (K := B)
  have hplace (j) (Q : WeilCurves.FunctionField.Place C N) (a : N) (ha : a ∈ Q.1) :
      D j a ∈ Q.1 :=
    derivation_mem_valuationSubring_of_etale_charts B hB N ht hf hi (D j)
      (hD j) (hD' j) Q.1 Q.algebraMap_mem ha
  have hmem := FreeCoverRigidity.mem_closure_of_derivations D hz hDz hplace x
  have hle : Subfield.closure (Set.range (algebraMap C N) ∪ {y : N | ∀ j, D j y = 0}) ≤
      ((algebraicClosure E T).toSubfield ⊔ (algebraMap C T).fieldRange).comap
        (algebraMap N T) := by
    rw [Subfield.closure_le]
    rintro y (⟨c, rfl⟩ | hy)
    · exact le_sup_right (a := (algebraicClosure E T).toSubfield) ⟨c, rfl⟩
    · exact le_sup_left (b := (algebraMap C T).fieldRange) (hker y hy)
  exact hle hmem

open WeilCurves.FunctionField (chartRing) in
/-- **Descent on the two charts of a parameter**, the geometric input
for Corollary 9.4 (`cor:full`). Let `t` come from the original function field.
Suppose the normalizations of the charts of `t` and `t⁻¹` in the finite Galois
extension are étale. Then every regular function on the first normalized chart
lies in the compositum of the old algebraic closure and the new constants.

The two charts cover the smooth proper model. Their normalizations give a
finite étale cover, which descends to the algebraic closure of the old constants
(compare Stacks Project, Tag 0A49). Here the descent is proved directly with
coefficient derivations. It holds for every element of the covering field. -/
theorem geometric_integral_of_etale_charts {K E C T : Type}
    [Field K] [CharZero K] [Field E] [Algebra K E] [Field C] [CharZero C]
    [IsAlgClosed C] [Field T] [IsAlgClosed T] [Algebra C T] [Algebra E T]
    (hE : IsCurveFunctionField K E) (i : K →+* C)
    (hi : (algebraMap C T).comp i = (algebraMap E T).comp (algebraMap K E))
    (B : IntermediateField C T)
    (hb : B = IntermediateField.adjoin C (Set.range (algebraMap E T)))
    (hB : IsCurveFunctionField C B)
    (N : IntermediateField B T) [FiniteDimensional B N] [IsGalois B N]
    (t : B) (ht : Transcendental C t) (htE : (t : T) ∈ Set.range (algebraMap E T))
    (hf : EtaleNormalization (chartRing C t) N)
    (hi' : EtaleNormalization (chartRing C t⁻¹) N)
    (x : N) (hx : IsIntegral (chartRing C t) x) :
    (x : T) ∈ (algebraicClosure E T).toSubfield ⊔ (algebraMap C T).fieldRange := by
  -- The descent gives containment for every field element.
  clear hx
  obtain ⟨ι, D, hDC, hDE, hker, hz, hDz⟩ :=
    FreeCoverRigidity.exists_horizontal_derivations_of_parameter hE i hi B hb hB N t ht htE
  have htE' : (t⁻¹ : B).val ∈ Set.range (algebraMap E T) := by
    obtain ⟨a, ha⟩ := htE
    exact ⟨a⁻¹, (map_inv₀ (algebraMap E T) a).trans (congrArg Inv.inv ha)⟩
  exact mem_compositum_of_etale_derivations B hB N t ht hf hi' D hker hz hDz
    (fun j ↦ ConstantExtension.derivation_preserves_chart hE i hi B hb N t ht htE
      (D j) (hDC j) (hDE j))
    (fun j ↦ ConstantExtension.derivation_preserves_chart hE i hi B hb N t⁻¹
      (WeilCurves.FunctionField.transcendental_inv ht) htE' (D j) (hDC j) (hDE j)) x

end SectionConjecture
