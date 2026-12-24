import SectionConjecture.Standard.PadicPlace
import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Complete splitting and embeddings into `ℂ_p`

Let `M/ℚ` be finite Galois and `v` a prime of `𝓞 ℚ` with rational prime `p`. Then `p` splits
completely in `M` (there are `[M : ℚ]` primes of `𝓞 M` over `v`) if and only if every embedding
`τ : M → ℂ_p` lands in `ℚ_p` (`ncard_primesOver_eq_finrank_iff`).

For `τ : M → ℂ_p` with place `w = cpPlace τ`, the extension of `τ` to the completion `M_w` has the
same image as `τ` up to closure, and `ℚ_v → M_w → ℂ_p` has image `ℚ_p`. Hence `τ` lands in `ℚ_p`
exactly when `ℚ_v → M_w` is onto, that is, `[M_w : ℚ_v] = e f = 1` (TauCeti's
`finrank_adicCompletion`). By the fundamental identity for Galois extensions this is equivalent to
complete splitting. J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter I, §9, and
Chapter II, §8.
-/

namespace SectionConjecture.Standard

open IsDedekindDomain Rat.HeightOneSpectrum
open scoped NumberField AdicCompletionExtension

variable {M : Type} [Field M] [NumberField M]

/-- The place of `τ : M → ℂ_p` lies over the prime of `𝓞 ℚ` with rational prime `p`. -/
theorem liesOver_cpPlace {p : ℕ} [Fact p.Prime] (τ : M →+* ℂ_[p])
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : natGenerator v = p) :
    (cpPlace τ).asIdeal.LiesOver v.asIdeal := by
  refine ⟨Ideal.IsMaximal.eq_of_le v.isMaximal Ideal.IsPrime.ne_top' ?_⟩
  rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal, absNorm_asIdeal, hv,
    Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap,
    map_natCast, mem_cpPlace_iff, show ((p : 𝓞 M) : M) = p by simp, map_natCast,
    show ((p : ℂ_[p])) = ((p : ℚ_[p]) : ℂ_[p]) by simp, PadicComplex.norm_extends', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)

/-- **The fundamental identity for Galois extensions**, for `M/ℚ`: with `P` a prime of `𝓞 M`
over `v`, there are `[M : ℚ]` primes over `v` exactly when `e(P) f(P) = 1`. -/
theorem ncard_primesOver_eq_finrank_iff_mul_eq_one [IsGalois ℚ M] (v : HeightOneSpectrum (𝓞 ℚ))
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver v.asIdeal] :
    (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank ℚ M ↔
      P.ramificationIdx (𝓞 ℚ) * P.inertiaDeg (𝓞 ℚ) = 1 := by
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 M)
    (M ≃ₐ[ℚ] M)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P (M ≃ₐ[ℚ] M),
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal P (M ≃ₐ[ℚ] M), IsGalois.card_aut_eq_finrank] at h
  have hn : Module.finrank ℚ M ≠ 0 := Module.finrank_pos.ne'
  constructor
  · intro hc
    rw [hc] at h
    exact (mul_eq_left₀ hn).mp h
  · intro hef
    rwa [hef, mul_one] at h

section Completion

/-- `ℚ_p → ℂ_p` is continuous. -/
theorem continuous_algebraMap_padic (p : ℕ) [Fact p.Prime] :
    Continuous (algebraMap ℚ_[p] ℂ_[p]) :=
  (AddMonoidHomClass.isometry_of_norm _ (fun x ↦ PadicComplex.norm_extends' p x)).continuous

/-- `ℚ_p` has closed image in `ℂ_p`. -/
theorem isClosed_range_algebraMap_padic (p : ℕ) [Fact p.Prime] :
    IsClosed (Set.range (algebraMap ℚ_[p] ℂ_[p])) :=
  (AddMonoidHomClass.isometry_of_norm _
    (fun x ↦ PadicComplex.norm_extends' p x)).isClosedEmbedding.isClosed_range

variable (v : HeightOneSpectrum (𝓞 ℚ)) [Fact (primesEquiv v : ℕ).Prime]
  (τ : M →+* ℂ_[primesEquiv v]) [(cpPlace τ).asIdeal.LiesOver v.asIdeal]

/-- `ℚ_v → M_w → ℂ_p`, for `w` the place of `τ`, has image `ℚ_p`: it is the continuous extension
of `ℚ → ℂ_p`, as is `ℚ_v ≃ ℚ_p → ℂ_p`. -/
theorem range_adicCompletionToCp_comp_adicCompletionExtension :
    Set.range ((adicCompletionToCp τ).comp
      (HeightOneSpectrum.adicCompletionExtension ℚ M v (cpPlace τ))) =
      Set.range (algebraMap ℚ_[primesEquiv v] ℂ_[primesEquiv v]) := by
  let e : v.adicCompletion ℚ →+* ℚ_[primesEquiv v] := adicCompletion.padicEquiv v
  have heq : (adicCompletionToCp τ).comp
      (HeightOneSpectrum.adicCompletionExtension ℚ M v (cpPlace τ)) =
      (algebraMap ℚ_[primesEquiv v] ℂ_[primesEquiv v]).comp e := by
    apply DFunLike.coe_injective
    refine (v.denseRange_algebraMap ℚ).equalizer
      ((continuous_adicCompletionToCp τ).comp
        (HeightOneSpectrum.continuous_adicCompletionExtension ℚ M v (cpPlace τ)))
      ((continuous_algebraMap_padic _).comp (map_continuous (adicCompletion.padicEquiv v)))
      (funext fun q ↦ ?_)
    simp only [Function.comp_apply, eq_ratCast]
    exact (map_ratCast _ q).trans (map_ratCast _ q).symm
  have hs : Set.range e = Set.univ :=
    Set.range_eq_univ.mpr (EquivLike.surjective (adicCompletion.padicEquiv v))
  rw [heq, RingHom.coe_comp, Set.range_comp, hs, Set.image_univ]

/-- `τ` lands in `ℚ_p` when the completion of `M` at its place has degree one over `ℚ_v`. -/
theorem range_subset_of_finrank_eq_one
    (h : Module.finrank (v.adicCompletion ℚ) ((cpPlace τ).adicCompletion M) = 1) :
    Set.range τ ⊆ Set.range (algebraMap ℚ_[primesEquiv v] ℂ_[primesEquiv v]) := by
  rintro _ ⟨x, rfl⟩
  have htop : (⊥ : Subalgebra (v.adicCompletion ℚ) ((cpPlace τ).adicCompletion M)) = ⊤ :=
    Subalgebra.bot_eq_top_iff_finrank_eq_one.mpr h
  have hx : algebraMap M ((cpPlace τ).adicCompletion M) x ∈
      (⊥ : Subalgebra (v.adicCompletion ℚ) ((cpPlace τ).adicCompletion M)) :=
    htop ▸ Algebra.mem_top
  obtain ⟨y, hy⟩ := Algebra.mem_bot.mp hx
  rw [← range_adicCompletionToCp_comp_adicCompletionExtension v τ,
    ← adicCompletionToCp_algebraMap, ← hy,
    HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
  exact ⟨y, rfl⟩

/-- Conversely, if `τ` lands in `ℚ_p`, the completion of `M` at its place has degree one. -/
theorem finrank_eq_one_of_range_subset
    (h : Set.range τ ⊆ Set.range (algebraMap ℚ_[primesEquiv v] ℂ_[primesEquiv v])) :
    Module.finrank (v.adicCompletion ℚ) ((cpPlace τ).adicCompletion M) = 1 := by
  have hf : ∀ z : (cpPlace τ).adicCompletion M,
      adicCompletionToCp τ z ∈ Set.range (algebraMap ℚ_[primesEquiv v] ℂ_[primesEquiv v]) :=
    fun z ↦ ((cpPlace τ).denseRange_algebraMap M).induction_on z
      ((isClosed_range_algebraMap_padic _).preimage (continuous_adicCompletionToCp τ))
      fun a ↦ by rw [adicCompletionToCp_algebraMap]; exact h ⟨a, rfl⟩
  refine Subalgebra.bot_eq_top_iff_finrank_eq_one.mp (eq_top_iff.mpr fun z _ ↦ ?_)
  rw [← range_adicCompletionToCp_comp_adicCompletionExtension v τ] at hf
  obtain ⟨y, hy⟩ := hf z
  refine Algebra.mem_bot.mpr ⟨y, (adicCompletionToCp τ).injective ?_⟩
  rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
  exact hy

end Completion

/-- **Complete splitting and embeddings into `ℂ_p`.** For `M/ℚ` finite Galois and `v` the prime
of `𝓞 ℚ` over `p`, there are `[M : ℚ]` primes of `𝓞 M` over `v` exactly when every embedding
`M → ℂ_p` lands in `ℚ_p`. -/
theorem ncard_primesOver_eq_finrank_iff [IsGalois ℚ M] (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ}
    [Fact p.Prime] (hv : natGenerator v = p) :
    (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank ℚ M ↔
      ∀ τ : M →+* ℂ_[p], Set.range τ ⊆ Set.range (algebraMap ℚ_[p] ℂ_[p]) := by
  have hv' : (primesEquiv v : ℕ) = p := hv
  subst hv'
  constructor
  · intro h τ
    have := liesOver_cpPlace τ v hv
    refine range_subset_of_finrank_eq_one v τ ?_
    rw [HeightOneSpectrum.finrank_adicCompletion,
      ← ncard_primesOver_eq_finrank_iff_mul_eq_one v (cpPlace τ).asIdeal]
    exact h
  · intro h
    let τ : M →+* ℂ_[primesEquiv v] :=
      (IsAlgClosed.lift : M →ₐ[ℚ] ℂ_[primesEquiv v]).toRingHom
    have := liesOver_cpPlace τ v hv
    rw [ncard_primesOver_eq_finrank_iff_mul_eq_one v (cpPlace τ).asIdeal,
      ← HeightOneSpectrum.finrank_adicCompletion (K := ℚ) (L := M) v (cpPlace τ)]
    exact finrank_eq_one_of_range_subset v τ (h τ)

end SectionConjecture.Standard
