import SectionConjecture.Standard.KummerDefect
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.WithVal

/-!
# The completion at the place of a `p`-adic embedding

Item #1026 of the Theorem 5.1 work list (#557), item 8 of the assembly sketch (#719). The
hypothesis `hloc` of `metrotower` gives points over `w.adicCompletion K`, while the local
statements work over a field `k` over `ℚ_p`. F1 takes `k = localField p σ₀`, the completion
`K_v ⊆ ℂ_p` of `KummerDefect.lean`. This file gives the comparison maps.

* `cpPlace σ`: the finite place of `K` of an embedding `σ : K → ℂ_p`, the algebraic integers
  that `σ` maps into the open unit ball. It does not lie over any `q` prime to `p`
  (`natCast_notMem_cpPlace`), which is the hypothesis of `hloc`.
* `adicCompletionToLocalField σ`: the `K`-algebra map `w.adicCompletion K →ₐ[K] localField p σ`
  for `w = cpPlace σ`, the extension of `σ` by the universal property of the completion. It is
  continuous. `localField p σ` is finite over `ℚ_p` (`finiteDimensional_localField`), hence
  closed in `ℂ_p`, and contains the image of the extension `adicCompletionToCp σ` to `ℂ_p`.

For an embedding into `ℚ_p` (`hsplit`) there is also the version with target `ℚ_p`:
* `exists_comp_eq_of_range_subset`: an embedding `σ₀ : K → ℂ_p` with image in `ℚ_p` factors
  through an embedding `σ : K → ℚ_p`.
* `padicPlace σ`: the finite place of `K` of `σ : K → ℚ_p`, the kernel of `𝓞_K → ℤ_p → ℤ/p`.
  It lies over `p` (`natCast_mem_padicPlace`), and not over any `q` prime to `p`
  (`natCast_notMem_padicPlace`), which is the hypothesis of `hloc`.
* `adicCompletionToPadic K p`: for `[Algebra K ℚ_[p]]`, the `K`-algebra map
  `w.adicCompletion K →ₐ[K] ℚ_p` for `w = padicPlace (algebraMap K ℚ_[p])`, the extension of
  `K → ℚ_p` by the universal property of the completion. It is continuous and bijective.

The construction follows `OAI.AlgebraicGeometry.PELModuli.CMPoints.LocalPadic`
(`embeddingPlace`, `embeddingCompletionHom`): the `w`-adic valuation and the pulled back
`p`-adic norm have the same valuation ring, so `K → ℚ_p` is uniformly inducing for the `w`-adic
uniformity.
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain UniformSpace
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

omit [NumberField K] in
/-- **An embedding into `ℂ_p` with image in `ℚ_p` comes from `ℚ_p`**: it factors through an
embedding `K → ℚ_p` (for `σ₀` and `hsplit` of `metrotower`). -/
theorem exists_comp_eq_of_range_subset (σ₀ : K →+* ℂ_[p])
    (h : Set.range σ₀ ⊆ Set.range (algebraMap ℚ_[p] ℂ_[p])) :
    ∃ σ : K →+* ℚ_[p], (algebraMap ℚ_[p] ℂ_[p]).comp σ = σ₀ := by
  let e : ℚ_[p] ≃+* (algebraMap ℚ_[p] ℂ_[p]).range :=
    RingEquiv.ofBijective (algebraMap ℚ_[p] ℂ_[p]).rangeRestrict
      ⟨fun x y hxy => (algebraMap ℚ_[p] ℂ_[p]).injective (congrArg Subtype.val hxy),
        (algebraMap ℚ_[p] ℂ_[p]).rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (σ₀.codRestrict _ fun x => h ⟨x, rfl⟩), ?_⟩
  ext x
  change ((e (e.symm _) : (algebraMap ℚ_[p] ℂ_[p]).range) : ℂ_[p]) = σ₀ x
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- Algebraic integers map to `ℤ_p` under an embedding `K → ℚ_p`. -/
def integersToPadicInt (σ : K →+* ℚ_[p]) : 𝓞 K →+* ℤ_[p] :=
  (σ.comp (algebraMap (𝓞 K) K)).codRestrict (PadicInt.subring p) fun a =>
    (IsIntegrallyClosed.isIntegral_iff.mp
      ((a.property.map σ.toIntAlgHom).tower_top : IsIntegral ℤ_[p] (σ (a : K)))).elim
      fun z hz => hz ▸ z.property

omit [NumberField K] in
@[simp]
theorem coe_integersToPadicInt (σ : K →+* ℚ_[p]) (a : 𝓞 K) :
    (integersToPadicInt σ a : ℚ_[p]) = σ (a : K) :=
  rfl

/-- **The finite place of an embedding `σ : K → ℚ_p`**: the kernel of `𝓞_K → ℤ_p → ℤ/p`, the
algebraic integers that `σ` maps into the open unit ball (`mem_padicPlace_iff`). -/
def padicPlace (σ : K →+* ℚ_[p]) : HeightOneSpectrum (𝓞 K) where
  asIdeal := RingHom.ker (PadicInt.toZMod.comp (integersToPadicInt σ))
  isPrime := RingHom.ker_isPrime _
  ne_bot := by
    intro h
    have hm : (p : 𝓞 K) ∈ RingHom.ker (PadicInt.toZMod.comp (integersToPadicInt σ)) := by
      rw [RingHom.mem_ker, map_natCast]
      exact ZMod.natCast_self p
    rw [h, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hm

theorem mem_padicPlace_iff (σ : K →+* ℚ_[p]) (a : 𝓞 K) :
    a ∈ (padicPlace σ).asIdeal ↔ ‖σ (a : K)‖ < 1 := by
  change PadicInt.toZMod (integersToPadicInt σ a) = 0 ↔ _
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  rfl

/-- The place of `σ` lies over `p`. -/
theorem natCast_mem_padicPlace (σ : K →+* ℚ_[p]) : (p : 𝓞 K) ∈ (padicPlace σ).asIdeal := by
  rw [mem_padicPlace_iff, show ((p : 𝓞 K) : K) = p by simp, map_natCast, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)

/-- The place of `σ` does not lie over any `q` prime to `p`. -/
theorem natCast_notMem_padicPlace (σ : K →+* ℚ_[p]) {q : ℕ} (hq : ¬ p ∣ q) :
    (q : 𝓞 K) ∉ (padicPlace σ).asIdeal := by
  rw [mem_padicPlace_iff, show ((q : 𝓞 K) : K) = q by simp, map_natCast,
    Padic.norm_natCast_lt_one_iff]
  exact hq

/-- The hypothesis of `hloc` in `metrotower` at the place of `σ`, for `p ∉ S₀`. -/
theorem natCast_notMem_padicPlace_of_ne (σ : K →+* ℚ_[p]) {S₀ : Finset Nat.Primes}
    (h : ∀ q ∈ S₀, (q : ℕ) ≠ p) : ∀ q ∈ S₀, ((q : ℕ) : 𝓞 K) ∉ (padicPlace σ).asIdeal :=
  fun q hq => natCast_notMem_padicPlace σ fun hd =>
    h q hq ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) q.prop).mp hd).symm

theorem norm_eq_one_of_notMem_padicPlace (σ : K →+* ℚ_[p]) (a : 𝓞 K)
    (ha : a ∉ (padicPlace σ).asIdeal) : ‖σ (a : K)‖ = 1 := by
  rw [mem_padicPlace_iff, not_lt] at ha
  exact le_antisymm (integersToPadicInt σ a).property ha

/-- The `w`-adic valuation of the place of `σ` and the pulled back `p`-adic norm are
equivalent: they have the same valuation ring. -/
theorem isEquiv_valuation_padicPlace (σ : K →+* ℚ_[p]) :
    ((padicPlace σ).valuation K).IsEquiv ((NormedField.valuation (K := ℚ_[p])).comap σ) := by
  let w := (NormedField.valuation (K := ℚ_[p])).comap σ
  have hle : HeightOneSpectrum.valuationSubringAtPrime K (padicPlace σ) ≤ w.valuationSubring := by
    rintro x ⟨a, s, hs, rfl⟩
    have hn : ‖σ (s : K)‖₊ = 1 := NNReal.coe_injective (norm_eq_one_of_notMem_padicPlace σ s hs)
    have ha : ‖σ (a : K)‖ ≤ 1 := (integersToPadicInt σ a).property
    change ‖σ ((a : K) * (s : K)⁻¹)‖₊ ≤ 1
    rw [← div_eq_mul_inv, map_div₀, nnnorm_div, hn, div_one]
    exact ha
  have htop : w.valuationSubring ≠ ⊤ := by
    intro h
    have hm : ((p : K)⁻¹) ∈ w.valuationSubring := by rw [h]; trivial
    change ‖σ (p : K)⁻¹‖₊ ≤ 1 at hm
    have hm' : ‖σ (p : K)⁻¹‖ ≤ 1 := hm
    rw [map_inv₀, map_natCast, norm_inv, Padic.norm_p, inv_inv] at hm'
    exact (not_le_of_gt (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)) hm'
  rw [Valuation.isEquiv_iff_valuationSubring,
    ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact ValuationSubring.eq_of_le_of_ne_top _ hle htop

/-- `σ` is uniformly inducing for the `w`-adic uniformity of its place. -/
theorem isUniformInducing_padicPlace (σ : K →+* ℚ_[p]) :
    IsUniformInducing (σ.comp (WithVal.equiv ((padicPlace σ).valuation K)).toRingHom) := by
  let : NormedField K := NormedField.induced K ℚ_[p] σ σ.injective
  have hi : Isometry σ := fun _ _ => rfl
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (by
      intro x y
      change ‖σ (x + y)‖ ≤ max ‖σ x‖ ‖σ y‖
      rw [map_add]
      exact Padic.nonarchimedean _ _)
  let : Valued K NNReal := NormedField.toValued
  let e := WithVal.uniformEquiv (R := K)
    (show Valued.v = ((NormedField.valuation (K := ℚ_[p])).comap σ) from rfl)
    (isEquiv_valuation_padicPlace σ)
  exact hi.isUniformInducing.comp e.isUniformInducing

/-- The ring map `w.adicCompletion K → ℚ_p` extending `σ`. -/
def adicCompletionToPadicHom (σ : K →+* ℚ_[p]) : (padicPlace σ).adicCompletion K →+* ℚ_[p] :=
  (Completion.extensionHom (σ.comp (WithVal.equiv ((padicPlace σ).valuation K)).toRingHom)
    (isUniformInducing_padicPlace σ).uniformContinuous.continuous).comp
      (HeightOneSpectrum.adicCompletion.equiv K (padicPlace σ)).toRingHom

theorem adicCompletionToPadicHom_algebraMap (σ : K →+* ℚ_[p]) (x : K) :
    adicCompletionToPadicHom σ (algebraMap K ((padicPlace σ).adicCompletion K) x) = σ x := by
  change Completion.extensionHom _ (isUniformInducing_padicPlace σ).uniformContinuous.continuous
      ((Completion.coe' ((WithVal.equiv ((padicPlace σ).valuation K)).symm x))) = σ x
  rw [Completion.extensionHom_coe]
  exact congrArg σ ((WithVal.equiv ((padicPlace σ).valuation K)).apply_symm_apply x)

theorem isUniformInducing_adicCompletionToPadicHom (σ : K →+* ℚ_[p]) :
    IsUniformInducing (adicCompletionToPadicHom σ) :=
  (Completion.isUniformInducing_extension (isUniformInducing_padicPlace σ)).comp
    (HeightOneSpectrum.adicCompletion.isUniformInducing_toCompletion K (padicPlace σ))

theorem bijective_adicCompletionToPadicHom (σ : K →+* ℚ_[p]) :
    Function.Bijective (adicCompletionToPadicHom σ) := by
  refine ⟨(adicCompletionToPadicHom σ).injective, ?_⟩
  have hdense : DenseRange (adicCompletionToPadicHom σ) := by
    refine (Padic.denseRange_ratCast p).mono ?_
    rintro y ⟨a, rfl⟩
    exact ⟨algebraMap K _ (a : K), by rw [adicCompletionToPadicHom_algebraMap, map_ratCast]⟩
  apply Set.range_eq_univ.mp
  have hclosed := (isUniformInducing_adicCompletionToPadicHom σ).isComplete_range.isClosed
  exact hclosed.closure_eq.symm.trans hdense.closure_range

section Qp

variable (K p) [Algebra K ℚ_[p]]

/-- **From the completion at a split place to `ℚ_p`** (#1026): for a `K`-algebra structure on
`ℚ_p`, the `K`-algebra map `w.adicCompletion K → ℚ_p` at the place `w` of
`algebraMap K ℚ_[p]`, the extension of `K → ℚ_p` by the universal property of the completion.
It is continuous (`continuous_adicCompletionToPadic`) and bijective
(`bijective_adicCompletionToPadic`). -/
def adicCompletionToPadic :
    (padicPlace (algebraMap K ℚ_[p])).adicCompletion K →ₐ[K] ℚ_[p] where
  toRingHom := adicCompletionToPadicHom (algebraMap K ℚ_[p])
  commutes' := adicCompletionToPadicHom_algebraMap (algebraMap K ℚ_[p])

theorem continuous_adicCompletionToPadic : Continuous (adicCompletionToPadic K p) :=
  (isUniformInducing_adicCompletionToPadicHom (algebraMap K ℚ_[p])).uniformContinuous.continuous

theorem bijective_adicCompletionToPadic : Function.Bijective (adicCompletionToPadic K p) :=
  bijective_adicCompletionToPadicHom (algebraMap K ℚ_[p])

end Qp

/-! ### The completion at the place of `σ : K → ℂ_p`, into `localField p σ` -/

section Cp

variable (σ : K →+* ℂ_[p])

omit [NumberField K] in
/-- Algebraic integers have norm at most `1` in `ℂ_p`. -/
theorem norm_le_one_cp (a : 𝓞 K) : ‖σ (a : K)‖ ≤ 1 := by
  let O := (NormedField.valuation (K := ℂ_[p])).valuationSubring
  have ha : IsIntegral O (σ (a : K)) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom O) σ (RingHom.ext_int _ _) a.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha
  rw [← hy]
  exact y.property

/-- The algebraic integers that `σ` maps into the open unit ball of `ℂ_p`. -/
def cpIdeal : Ideal (𝓞 K) where
  carrier := {a | ‖σ (a : K)‖ < 1}
  add_mem' {a b} ha hb := by
    change ‖σ ((a : K) + (b : K))‖ < 1
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    change ‖σ ((c : K) * (a : K))‖ < 1
    change ‖σ (a : K)‖ < 1 at ha
    rw [map_mul, norm_mul]
    have hc : ‖σ (c : K)‖ ≤ 1 := norm_le_one_cp σ c
    calc ‖σ (c : K)‖ * ‖σ (a : K)‖ ≤ 1 * ‖σ (a : K)‖ := by gcongr
      _ < 1 := by rwa [one_mul]

/-- **The finite place of an embedding `σ : K → ℂ_p`**: the algebraic integers that `σ` maps
into the open unit ball (`mem_cpPlace_iff`). -/
def cpPlace : HeightOneSpectrum (𝓞 K) where
  asIdeal := cpIdeal σ
  isPrime := by
    refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
    · have h1 : (1 : 𝓞 K) ∈ cpIdeal σ := h ▸ Submodule.mem_top
      change ‖σ ((1 : 𝓞 K) : K)‖ < 1 at h1
      simp at h1
    · change ‖σ ((a * b : 𝓞 K) : K)‖ < 1 at hab
      change ‖σ ((a : K) * (b : K))‖ < 1 at hab
      rw [map_mul, norm_mul] at hab
      by_contra hn
      simp only [not_or] at hn
      have ha : 1 ≤ ‖σ (a : K)‖ := not_lt.mp hn.1
      have hb : 1 ≤ ‖σ (b : K)‖ := not_lt.mp hn.2
      exact hab.not_ge (one_le_mul_of_one_le_of_one_le ha hb)
  ne_bot := by
    intro h
    have hm : (p : 𝓞 K) ∈ cpIdeal σ := by
      change ‖σ ((p : 𝓞 K) : K)‖ < 1
      rw [show ((p : 𝓞 K) : K) = p by simp, map_natCast,
        show ((p : ℂ_[p])) = ((p : ℚ_[p]) : ℂ_[p]) by simp, PadicComplex.norm_extends',
        Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
    rw [h, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hm

theorem mem_cpPlace_iff (a : 𝓞 K) : a ∈ (cpPlace σ).asIdeal ↔ ‖σ (a : K)‖ < 1 :=
  Iff.rfl

/-- The place of `σ` does not lie over any `q` prime to `p`. -/
theorem natCast_notMem_cpPlace {q : ℕ} (hq : ¬ p ∣ q) : (q : 𝓞 K) ∉ (cpPlace σ).asIdeal := by
  rw [mem_cpPlace_iff, show ((q : 𝓞 K) : K) = q by simp, map_natCast,
    show ((q : ℂ_[p])) = ((q : ℚ_[p]) : ℂ_[p]) by simp, PadicComplex.norm_extends',
    Padic.norm_natCast_lt_one_iff]
  exact hq

/-- The hypothesis of `hloc` in `metrotower` at the place of `σ`, for `p ∉ S₀`. -/
theorem natCast_notMem_cpPlace_of_ne {S₀ : Finset Nat.Primes} (h : ∀ q ∈ S₀, (q : ℕ) ≠ p) :
    ∀ q ∈ S₀, ((q : ℕ) : 𝓞 K) ∉ (cpPlace σ).asIdeal :=
  fun q hq => natCast_notMem_cpPlace σ fun hd =>
    h q hq ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) q.prop).mp hd).symm

/-- The `w`-adic valuation of the place of `σ` and the pulled back norm of `ℂ_p` are
equivalent. -/
theorem isEquiv_valuation_cpPlace :
    ((cpPlace σ).valuation K).IsEquiv ((NormedField.valuation (K := ℂ_[p])).comap σ) := by
  let w := (NormedField.valuation (K := ℂ_[p])).comap σ
  have hle : HeightOneSpectrum.valuationSubringAtPrime K (cpPlace σ) ≤ w.valuationSubring := by
    rintro x ⟨a, s, hs, rfl⟩
    have hs' : ‖σ (s : K)‖ = 1 :=
      le_antisymm (norm_le_one_cp σ s) (not_lt.mp ((mem_cpPlace_iff σ s).not.mp hs))
    have hn : ‖σ (s : K)‖₊ = 1 := NNReal.coe_injective hs'
    change ‖σ ((a : K) * (s : K)⁻¹)‖₊ ≤ 1
    rw [← div_eq_mul_inv, map_div₀, nnnorm_div, hn, div_one]
    exact norm_le_one_cp σ a
  have htop : w.valuationSubring ≠ ⊤ := by
    intro h
    have hm : ((p : K)⁻¹) ∈ w.valuationSubring := by rw [h]; trivial
    change ‖σ (p : K)⁻¹‖₊ ≤ 1 at hm
    have hm' : ‖σ (p : K)⁻¹‖ ≤ 1 := hm
    rw [map_inv₀, map_natCast, norm_inv, show ((p : ℂ_[p])) = ((p : ℚ_[p]) : ℂ_[p]) by simp,
      PadicComplex.norm_extends', Padic.norm_p, inv_inv] at hm'
    exact (not_le_of_gt (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)) hm'
  rw [Valuation.isEquiv_iff_valuationSubring,
    ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact ValuationSubring.eq_of_le_of_ne_top _ hle htop

/-- `σ` is uniformly inducing for the `w`-adic uniformity of its place. -/
theorem isUniformInducing_cpPlace :
    IsUniformInducing (σ.comp (WithVal.equiv ((cpPlace σ).valuation K)).toRingHom) := by
  let : NormedField K := NormedField.induced K ℂ_[p] σ σ.injective
  have hi : Isometry σ := fun _ _ => rfl
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (by
      intro x y
      change ‖σ (x + y)‖ ≤ max ‖σ x‖ ‖σ y‖
      rw [map_add]
      exact IsUltrametricDist.norm_add_le_max _ _)
  let : Valued K NNReal := NormedField.toValued
  let e := WithVal.uniformEquiv (R := K)
    (show Valued.v = ((NormedField.valuation (K := ℂ_[p])).comap σ) from rfl)
    (isEquiv_valuation_cpPlace σ)
  exact hi.isUniformInducing.comp e.isUniformInducing

/-- The ring map `w.adicCompletion K → ℂ_p` extending `σ`. -/
def adicCompletionToCp : (cpPlace σ).adicCompletion K →+* ℂ_[p] :=
  (Completion.extensionHom (σ.comp (WithVal.equiv ((cpPlace σ).valuation K)).toRingHom)
    (isUniformInducing_cpPlace σ).uniformContinuous.continuous).comp
      (HeightOneSpectrum.adicCompletion.equiv K (cpPlace σ)).toRingHom

theorem adicCompletionToCp_algebraMap (x : K) :
    adicCompletionToCp σ (algebraMap K ((cpPlace σ).adicCompletion K) x) = σ x := by
  change Completion.extensionHom _ (isUniformInducing_cpPlace σ).uniformContinuous.continuous
      ((Completion.coe' ((WithVal.equiv ((cpPlace σ).valuation K)).symm x))) = σ x
  rw [Completion.extensionHom_coe]
  exact congrArg σ ((WithVal.equiv ((cpPlace σ).valuation K)).apply_symm_apply x)

theorem continuous_adicCompletionToCp : Continuous (adicCompletionToCp σ) :=
  (Completion.continuous_extension).comp
    (HeightOneSpectrum.adicCompletion.isUniformInducing_toCompletion K
      (cpPlace σ)).uniformContinuous.continuous

/-- `localField p σ` is finite dimensional over `ℚ_p`. -/
theorem finiteDimensional_localField : FiniteDimensional ℚ_[p] (localField p σ) := by
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := ℚ) (M := K)
  have heq : localField p σ = IntermediateField.adjoin ℚ_[p] (Set.range (σ ∘ b)) := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin.mono _ _ _ (Set.range_comp_subset_range b σ))
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Submodule.span ℚ (Set.range b) := hb ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => simpa using add_mem hy hz
    | smul q y _ hy =>
      rw [Rat.smul_def, map_mul, map_ratCast]
      exact mul_mem (by simp) hy
  rw [heq]
  refine IntermediateField.finiteDimensional_adjoin ?_
  rintro _ ⟨i, rfl⟩
  exact ((Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map σ.toRatAlgHom).tower_top

theorem isClosed_localField : IsClosed (localField p σ : Set ℂ_[p]) := by
  have : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule (localField p σ).toSubalgebra) :=
    finiteDimensional_localField σ
  exact Submodule.closed_of_finiteDimensional
    (localField p σ).toSubalgebra.toSubmodule

theorem adicCompletionToCp_mem (x : (cpPlace σ).adicCompletion K) :
    adicCompletionToCp σ x ∈ localField p σ := by
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.adicCompletion.ofCompletion_surjective K (cpPlace σ) x
  induction y using Completion.induction_on with
  | hp =>
    exact (isClosed_localField σ).preimage
      ((continuous_adicCompletionToCp σ).comp (continuous_induced_rng.mpr continuous_id))
  | ih a =>
    change Completion.extensionHom _ (isUniformInducing_cpPlace σ).uniformContinuous.continuous
      (a : ((cpPlace σ).valuation K).Completion) ∈ _
    rw [Completion.extensionHom_coe]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩

/-- **From the completion at the place of `σ` to `K_v = localField p σ`** (#1026): for an
embedding `σ : K → ℂ_p`, the `K`-algebra map `w.adicCompletion K → localField p σ` at the place
`w = cpPlace σ`, the extension of `σ` by the universal property of the completion
(`localField p σ` is finite over `ℚ_p`, hence closed in `ℂ_p`). It is continuous
(`continuous_adicCompletionToLocalField`). -/
def adicCompletionToLocalField : (cpPlace σ).adicCompletion K →ₐ[K] localField p σ where
  toRingHom := (adicCompletionToCp σ).codRestrict (localField p σ) (adicCompletionToCp_mem σ)
  commutes' x := Subtype.ext (adicCompletionToCp_algebraMap σ x)

theorem coe_adicCompletionToLocalField (x : (cpPlace σ).adicCompletion K) :
    (adicCompletionToLocalField σ x : ℂ_[p]) = adicCompletionToCp σ x :=
  rfl

theorem continuous_adicCompletionToLocalField : Continuous (adicCompletionToLocalField σ) :=
  continuous_induced_rng.mpr (continuous_adicCompletionToCp σ)

end Cp

end SectionConjecture.Standard
