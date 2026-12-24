import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.WithVal

/-!
# The completion at the place of an embedding into `ℚ_p`

Item #1026 of the Theorem 5.1 work list (#557), item 8 of the assembly sketch (#719). The
hypothesis `hloc` of `metrotower` gives points over `w.adicCompletion K`, while the local
statements work over a field `k` over `ℚ_p`, here `k = ℚ_p` with `K → ℚ_p` given by `σ₀`
(`hsplit`). This file gives the comparison map.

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

end SectionConjecture.Standard
