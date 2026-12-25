import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.RingTheory.Trace.Basic
import SectionConjecture.Foundations.CpExtensions

/-!
# Norms and traces in the comparison of differents

In Lemma 2.2 (draft §2, `intnorms.tex` l.200–208), the map from `L` to `EσL` depends
on the chosen embedding `σ`. We measure norms on the two fields using independent
embeddings into `ℂ_[p]`.
-/

namespace SectionConjecture.CpExt

variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra ℚ_[p] M]
  [FiniteDimensional ℚ_[p] M]

/-- In Lemma 2.2 (draft §2, `intnorms.tex` l.201–208), every `ℚ_[p]`-embedding of a
finite extension into `ℂ_[p]` induces the same norm. -/
theorem norm_algHom_eq (σ σ' : M →ₐ[ℚ_[p]] ℂ_[p]) (y : M) : ‖σ y‖ = ‖σ' y‖ := by
  have h (ρ : M →ₐ[ℚ_[p]] ℂ_[p]) : ‖ρ y‖ = spectralNorm ℚ_[p] M y := by
    let : NormedField M := NormedField.induced M ℂ_[p] ρ ρ.injective
    let : NormedAlgebra ℚ_[p] M := NormedAlgebra.induced ℚ_[p] M ℂ_[p] ρ
    exact NormedAlgebra.norm_eq_spectralNorm ℚ_[p] y
  exact (h σ).trans (h σ').symm

variable {K : Type} [Field K] [Algebra ℚ_[p] K] [Algebra K M] [IsScalarTower ℚ_[p] K M]

/-- The trace in either tower of Lemma 2.2 (draft §2, `intnorms.tex` l.204–208)
does not increase the norm, even when `σ` does not extend `τ`. -/
theorem norm_trace_le (τ : K →ₐ[ℚ_[p]] ℂ_[p]) (σ : M →ₐ[ℚ_[p]] ℂ_[p]) (y : M) :
    ‖τ (Algebra.trace K M y)‖ ≤ ‖σ y‖ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ_[p] K M
  let : Algebra K ℂ_[p] := τ.toRingHom.toAlgebra
  let : IsScalarTower ℚ_[p] K ℂ_[p] := .of_algHom τ
  change ‖algebraMap K ℂ_[p] (Algebra.trace K M y)‖ ≤ ‖σ y‖
  rw [trace_eq_sum_embeddings]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun ρ _ ↦
    (norm_algHom_eq (ρ.restrictScalars ℚ_[p]) σ y).le

/-- The inverse different in `CpExt.different` is bounded for each extension in the
two towers of Lemma 2.2 (draft §2, `intnorms.tex` l.74–86 and l.204–208). -/
theorem norm_le_of_trace_mul_le_one (τ : K →ₐ[ℚ_[p]] ℂ_[p]) (σ : M →ₐ[ℚ_[p]] ℂ_[p])
    (x : M) (h : ∀ y : M, ‖σ y‖ ≤ 1 → ‖τ (Algebra.trace K M (x * y))‖ ≤ 1) :
    ‖σ x‖ ≤ ‖((p * Module.finrank K M : ℕ) : ℂ_[p])⁻¹‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero]
    exact norm_nonneg _
  apply le_of_not_gt
  intro hlt
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ_[p] K M
  have hd : (Module.finrank K M : K) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let c := ((p * Module.finrank K M : ℕ) : K)⁻¹
  have hy : ‖σ (algebraMap K M c / x)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    simpa only [c, map_inv₀, map_natCast] using hlt.le
  have htrace : Algebra.trace K M (algebraMap K M c) = (p : K)⁻¹ := by
    rw [Algebra.trace_algebraMap, nsmul_eq_mul]
    unfold c
    rw [Nat.cast_mul, mul_inv_rev, mul_inv_cancel_left₀ hd]
  have hxy := h _ hy
  rw [mul_div_cancel₀ _ hx, htrace, map_inv₀, map_natCast, norm_inv,
    ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p, inv_inv] at hxy
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact hp.not_ge hxy

/-- The trace dual of the unit ball in Lemma 2.2 (draft §2, `intnorms.tex` l.74–86),
using the chosen embeddings of the base field and the extension. -/
private def inverseDifferent (τ : K →ₐ[ℚ_[p]] ℂ_[p]) (σ : M →ₐ[ℚ_[p]] ℂ_[p]) : Set M :=
  {x | ∀ y : M, ‖σ y‖ ≤ 1 → ‖τ (Algebra.trace K M (x * y))‖ ≤ 1}

/-- The set whose supremum occurs in `different` (draft §2, `intnorms.tex` l.74–86). -/
private def inverseDifferentNorms (τ : K →ₐ[ℚ_[p]] ℂ_[p]) (σ : M →ₐ[ℚ_[p]] ℂ_[p]) : Set ℝ :=
  (fun x ↦ ‖σ x‖) '' inverseDifferent τ σ

/-- The norms in the inverse different are bounded (draft §2, `intnorms.tex` l.74–86). -/
private theorem bddAbove_inverseDifferentNorms (τ : K →ₐ[ℚ_[p]] ℂ_[p])
    (σ : M →ₐ[ℚ_[p]] ℂ_[p]) : BddAbove (inverseDifferentNorms τ σ) := by
  refine ⟨‖((p * Module.finrank K M : ℕ) : ℂ_[p])⁻¹‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact norm_le_of_trace_mul_le_one τ σ x hx

/-- The inverse different contains one (draft §2, `intnorms.tex` l.74–86). -/
private theorem one_mem_inverseDifferentNorms (τ : K →ₐ[ℚ_[p]] ℂ_[p])
    (σ : M →ₐ[ℚ_[p]] ℂ_[p]) : 1 ∈ inverseDifferentNorms τ σ := by
  refine ⟨1, ?_, by simp⟩
  intro y hy
  rw [one_mul]
  exact (norm_trace_le τ σ y).trans hy

/-- In the tower through `L` in Lemma 2.2 (draft §2, `intnorms.tex` l.201–208),
any `K`-embedding into `M` carries the inverse different over `K` into that of `M/K`. -/
private theorem map_mem_inverseDifferent {L : Type} [Field L] [Algebra ℚ_[p] L]
    [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional K L]
    (τ : K →ₐ[ℚ_[p]] ℂ_[p]) (σ : L →ₐ[ℚ_[p]] ℂ_[p]) (ρ : M →ₐ[ℚ_[p]] ℂ_[p])
    (ι : L →ₐ[K] M) {x : L} (hx : x ∈ inverseDifferent τ σ) :
    ι x ∈ inverseDifferent τ ρ := by
  let : Algebra L M := ι.toRingHom.toAlgebra
  let : IsScalarTower K L M := .of_algHom ι
  let : IsScalarTower ℚ_[p] L M := .of_algHom (ι.restrictScalars ℚ_[p])
  have : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite ℚ_[p] L M
  intro y hy
  change ‖τ (Algebra.trace K M (algebraMap L M x * y))‖ ≤ 1
  rw [← Algebra.trace_trace (S := L), LinearMap.map_algebraMap_mul]
  exact hx _ ((norm_trace_le σ ρ y).trans hy)

omit [IsScalarTower ℚ_[p] K M] in
/-- In the tower through `E` in Lemma 2.2 (draft §2, `intnorms.tex` l.204–208),
tracing the product of an element of the inverse different of `M/K` and an integral
element of `M` gives an element of the inverse different of `E/K`. -/
private theorem trace_mul_mem_inverseDifferent {E : Type} [Field E] [Algebra ℚ_[p] E]
    [Algebra K E] [FiniteDimensional K E] [FiniteDimensional ℚ_[p] E]
    [Algebra E M] [IsScalarTower K E M] [IsScalarTower ℚ_[p] E M]
    (τ : K →ₐ[ℚ_[p]] ℂ_[p]) (σ : E →ₐ[ℚ_[p]] ℂ_[p]) (ρ : M →ₐ[ℚ_[p]] ℂ_[p])
    {u y : M} (hu : u ∈ inverseDifferent τ ρ) (hy : ‖ρ y‖ ≤ 1) :
    Algebra.trace E M (u * y) ∈ inverseDifferent τ σ := by
  have : FiniteDimensional E M := Module.Finite.of_restrictScalars_finite ℚ_[p] E M
  intro a ha
  have ha' : ‖ρ (algebraMap E M a)‖ ≤ 1 :=
    (norm_algHom_eq (ρ.comp (IsScalarTower.toAlgHom ℚ_[p] E M)) σ a).trans_le ha
  have h := hu (y * algebraMap E M a) (by
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans ha')
  rw [← mul_assoc, ← Algebra.trace_trace (S := E), LinearMap.map_mul_algebraMap] at h
  exact h

variable (p)

/-- Uniform comparison for descent in Lemma 2.2 (draft §2, `intnorms.tex` l.200–215).
The loss `log_p ‖(p [E:k])⁻¹‖` works for every `L`, every `M/E` and every `k`-embedding
of `L` into `M`, even if the embedding does not commute with the inclusions into `ℂ_[p]`. -/
theorem exists_different_le_add {k : Type} [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
    (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E] :
    ∃ c : ℝ, ∀ (L : IntermediateField k ℂ_[p]) [FiniteDimensional k L]
      (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M] (_ : L →ₐ[k] M),
        different p k L ≤ different p E M + c := by
  let d := p * Module.finrank k E
  have hd : (d : ℂ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Fact.out : p.Prime).ne_zero Module.finrank_pos.ne')
  refine ⟨Real.logb p ‖(d : ℂ_[p])⁻¹‖, ?_⟩
  intro L _ M _ ι
  have : IsScalarTower ℚ_[p] E ℂ_[p] := IsScalarTower.to₁₃₄ ℚ_[p] k E ℂ_[p]
  have : IsScalarTower ℚ_[p] k M := IsScalarTower.to₁₂₄ ℚ_[p] k E M
  have : FiniteDimensional ℚ_[p] E := Module.Finite.trans k E
  have : FiniteDimensional ℚ_[p] L := Module.Finite.trans k L
  have : FiniteDimensional ℚ_[p] M := Module.Finite.trans E M
  let τ := IsScalarTower.toAlgHom ℚ_[p] k ℂ_[p]
  let ε := E.val.restrictScalars ℚ_[p]
  let σ := L.val.restrictScalars ℚ_[p]
  let ρ := M.val.restrictScalars ℚ_[p]
  change Real.logb p (sSup (inverseDifferentNorms τ σ)) ≤
    Real.logb p (sSup (inverseDifferentNorms ε ρ)) + Real.logb p ‖(d : ℂ_[p])⁻¹‖
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hL := one_mem_inverseDifferentNorms τ σ
  have hM := bddAbove_inverseDifferentNorms ε ρ
  have hpos := lt_csSup_of_lt hM (one_mem_inverseDifferentNorms ε ρ) zero_lt_one
  rw [← Real.logb_mul hpos.ne' (norm_ne_zero_iff.mpr (inv_ne_zero hd))]
  refine Real.logb_le_logb_of_le hp
    (lt_csSup_of_lt (bddAbove_inverseDifferentNorms τ σ) hL zero_lt_one) (csSup_le ⟨1, hL⟩ ?_)
  rintro _ ⟨x, hx, rfl⟩
  change ‖σ x‖ ≤ _
  -- Transport along ι, then clear the inverse different of E/k with the fixed scalar d.
  have hu := map_mem_inverseDifferent τ σ ρ ι hx
  have hdx : (d : M) * ι x ∈ inverseDifferent ε ρ := by
    intro y hy
    have hz := norm_le_of_trace_mul_le_one τ ε _ (trace_mul_mem_inverseDifferent τ ε ρ hu hy)
    rw [norm_inv] at hz
    rw [mul_assoc, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, map_mul, map_natCast, norm_mul]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans mul_inv_le_one
  have hbound : ‖ρ ((d : M) * ι x)‖ ≤ sSup (inverseDifferentNorms ε ρ) :=
    le_csSup hM ⟨_, hdx, rfl⟩
  rw [map_mul, map_natCast, norm_mul] at hbound
  rw [norm_inv, le_mul_inv_iff₀' (norm_pos_iff.mpr hd),
    norm_algHom_eq σ (ρ.comp (ι.restrictScalars ℚ_[p])) x]
  exact hbound


/-- The different bounds the norm of every element of the trace dual of the unit ball
(draft §2, `intnorms.tex` l.66–75). -/
theorem norm_le_rpow_of_different_le {k : Type} [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
    (L : IntermediateField k ℂ_[p]) [FiniteDimensional k L] (x : L)
    (hx : ∀ y : L, ‖(y : ℂ_[p])‖ ≤ 1 →
      ‖algebraMap k ℂ_[p] (Algebra.trace k L (x * y))‖ ≤ 1)
    {H : ℝ} (hH : different p k L ≤ H) :
    ‖(x : ℂ_[p])‖ ≤ (p : ℝ) ^ H := by
  have : FiniteDimensional ℚ_[p] L := Module.Finite.trans k L
  let τ := IsScalarTower.toAlgHom ℚ_[p] k ℂ_[p]
  let σ := L.val.restrictScalars ℚ_[p]
  have hbdd := bddAbove_inverseDifferentNorms τ σ
  have hpos := lt_csSup_of_lt hbdd (one_mem_inverseDifferentNorms τ σ) zero_lt_one
  have hxle : ‖σ x‖ ≤ sSup (inverseDifferentNorms τ σ) :=
    le_csSup hbdd ⟨x, hx, rfl⟩
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact hxle.trans ((Real.logb_le_iff_le_rpow hp hpos).mp hH)

end SectionConjecture.CpExt
