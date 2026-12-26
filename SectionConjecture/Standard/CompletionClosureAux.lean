import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.Valued.ValuedField

/-!
# Auxiliary lemmas on closures of discretely valued subfields

Let `w` be a valuation on a field `E` and `F` a subfield whose nonzero integral elements have the
values `w t ^ n` for one `t ∈ F` with `0 < w t < 1`. Then `w ∩ F` is a discrete valuation ring with
uniformizer `t` (`isDiscreteValuationRing_comap_subtype`), and it is adically complete as soon as
`F` contains the limits of the sequences that converge `t`-adically
(`isAdicComplete_comap_subtype`). For a complete topology defined by a valuation, sequences that
are Cauchy for the powers of a topologically nilpotent `t` converge (`exists_limit_of_pow`).
The last section compares the values of `v` on a field `L` with the powers of a uniformizer of
the discrete valuation ring that `v` induces on a subfield.
-/

namespace SectionConjecture.Standard.CompletionClosure

open IsLocalRing Filter Topology

section Algebra

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
  {F : Subfield E} {t : E}

/-- An element of `w ∩ F` is a unit when its value is `1`. -/
theorem isUnit_of_valuation_eq_one {x : w.valuationSubring.comap F.subtype}
    (hx : w (x : F) = 1) : IsUnit x := by
  have h0 : (x : F) ≠ 0 := by
    intro h
    simp [h] at hx
  refine IsUnit.of_mul_eq_one ⟨(x : F)⁻¹, ?_⟩ (Subtype.ext (mul_inv_cancel₀ h0))
  simp [ValuationSubring.mem_comap, hx]

/-- In `w ∩ F`, divisibility is the order of the values. -/
theorem dvd_of_valuation_le {x y : w.valuationSubring.comap F.subtype}
    (h : w (y : F) ≤ w (x : F)) : x ∣ y := by
  by_cases h0 : (x : F) = 0
  · have : (y : F) = 0 := by simpa [h0] using h
    rw [show y = 0 from Subtype.ext this]
    exact dvd_zero x
  refine ⟨⟨(y : F) / (x : F), ?_⟩, Subtype.ext (mul_div_cancel₀ _ h0).symm⟩
  rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
  simpa using div_le_one_of_le₀ h zero_le

/-- The elements of `w ∩ F` have value at most `1`. -/
theorem valuation_coe_le_one (x : w.valuationSubring.comap F.subtype) : w (x : F) ≤ 1 :=
  x.2

/-- If every nonzero element of `w ∩ F` has value `w t ^ n` for some `n`, with `t ∈ F` and
`0 < w t < 1`, then `t` is irreducible in `w ∩ F`. -/
theorem irreducible_of_values (htF : t ∈ F) (h1 : w t < 1) (h0 : t ≠ 0)
    (hval : ∀ x ∈ F, x ≠ 0 → w x ≤ 1 → ∃ n : ℕ, w x = w t ^ n) :
    Irreducible (⟨⟨t, htF⟩, h1.le⟩ : w.valuationSubring.comap F.subtype) := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hb' : t * ((b : F) : E) = 1 :=
      congrArg (fun z : w.valuationSubring.comap F.subtype ↦ ((z : F) : E)) hb
    have := congrArg w hb'
    rw [map_mul, map_one] at this
    exact (mul_lt_one_of_lt_of_le h1 (valuation_coe_le_one b)).ne this
  · have hab' : t = ((a : F) : E) * ((b : F) : E) :=
      congrArg (fun z : w.valuationSubring.comap F.subtype ↦ ((z : F) : E)) hab
    have ha0 : ((a : F) : E) ≠ 0 := fun h ↦ h0 (by rw [hab', h, zero_mul])
    have hb0 : ((b : F) : E) ≠ 0 := fun h ↦ h0 (by rw [hab', h, mul_zero])
    obtain ⟨n, hn⟩ := hval _ (a : F).2 ha0 (valuation_coe_le_one a)
    obtain ⟨m, hm⟩ := hval _ (b : F).2 hb0 (valuation_coe_le_one b)
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact Or.inl (isUnit_of_valuation_eq_one (by simpa using hn))
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact Or.inr (isUnit_of_valuation_eq_one (by simpa using hm))
    exfalso
    have hle : w t ≤ w t * w t := by
      conv_lhs => rw [hab', map_mul, hn, hm]
      exact mul_le_mul' (pow_le_of_le_one zero_le h1.le hn0.ne')
        (pow_le_of_le_one zero_le h1.le hm0.ne')
    have hlt : w t * w t < w t :=
      mul_lt_of_lt_one_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h0)) h1
    exact hle.not_gt hlt

/-- If every nonzero element of `w ∩ F` has value `w t ^ n` for some `n`, with `t ∈ F` and
`0 < w t < 1`, then `w ∩ F` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_comap_subtype (htF : t ∈ F) (h1 : w t < 1) (h0 : t ≠ 0)
    (hval : ∀ x ∈ F, x ≠ 0 → w x ≤ 1 → ∃ n : ℕ, w x = w t ^ n) :
    IsDiscreteValuationRing (w.valuationSubring.comap F.subtype) := by
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨_, irreducible_of_values htF h1 h0 hval, fun {x} hx ↦ ?_⟩
  have hx0 : ((x : F) : E) ≠ 0 := fun h ↦ hx (Subtype.ext (Subtype.ext h))
  obtain ⟨n, hn⟩ := hval _ (x : F).2 hx0 (valuation_coe_le_one x)
  refine ⟨n, associated_of_dvd_dvd (dvd_of_valuation_le ?_) (dvd_of_valuation_le ?_)⟩
  · simp [hn]
  · simp [hn]

/-- In the situation of `isDiscreteValuationRing_comap_subtype`, the `n`-th power of the maximal
ideal consists of the elements of value at most `w t ^ n`. -/
theorem mem_maximalIdeal_pow_iff (htF : t ∈ F) (h1 : w t < 1) (h0 : t ≠ 0)
    (hval : ∀ x ∈ F, x ≠ 0 → w x ≤ 1 → ∃ n : ℕ, w x = w t ^ n)
    (x : w.valuationSubring.comap F.subtype) (n : ℕ) :
    x ∈ maximalIdeal (w.valuationSubring.comap F.subtype) ^ n ↔ w (x : F) ≤ w t ^ n := by
  have := isDiscreteValuationRing_comap_subtype htF h1 h0 hval
  rw [(irreducible_of_values htF h1 h0 hval).maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  refine ⟨?_, fun h ↦ dvd_of_valuation_le (by simpa using h)⟩
  rintro ⟨y, rfl⟩
  simpa using mul_le_of_le_one_right' (a := w t ^ n) (valuation_coe_le_one y)

/-- In the situation of `isDiscreteValuationRing_comap_subtype`, the discrete valuation ring
`w ∩ F` is adically complete if `F` contains a limit of every sequence `f` with
`w (f m - f n) ≤ w t ^ m` for `m ≤ n`. -/
theorem isAdicComplete_comap_subtype (htF : t ∈ F) (h1 : w t < 1) (h0 : t ≠ 0)
    (hval : ∀ x ∈ F, x ≠ 0 → w x ≤ 1 → ∃ n : ℕ, w x = w t ^ n)
    (hlim : ∀ f : ℕ → E, (∀ n, f n ∈ F) → (∀ m n, m ≤ n → w (f m - f n) ≤ w t ^ m) →
      ∃ l ∈ F, ∀ n, w (f n - l) ≤ w t ^ n) :
    IsAdicComplete (maximalIdeal (w.valuationSubring.comap F.subtype))
      (w.valuationSubring.comap F.subtype) := by
  have := isDiscreteValuationRing_comap_subtype htF h1 h0 hval
  have key := mem_maximalIdeal_pow_iff htF h1 h0 hval
  have hprec : IsPrecomplete (maximalIdeal (w.valuationSubring.comap F.subtype))
      (w.valuationSubring.comap F.subtype) := by
    refine ⟨fun f hf ↦ ?_⟩
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, key] at hf ⊢
    obtain ⟨l, hlF, hl⟩ := hlim (fun n ↦ ((f n : F) : E)) (fun n ↦ (f n : F).2)
      (fun m n hmn ↦ hf hmn)
    have hl1 : w l ≤ 1 := by
      have h := w.map_sub ((f 0 : F) : E) (((f 0 : F) : E) - l)
      rw [sub_sub_cancel] at h
      exact h.trans (max_le (valuation_coe_le_one _) (by simpa using hl 0))
    exact ⟨⟨⟨l, hlF⟩, hl1⟩, hl⟩
  exact { toIsHausdorff := inferInstance, toIsPrecomplete := hprec }

end Algebra

section Topology

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ] [hv : Valued E Γ]

/-- Balls `{z | w (z - x) < w y}`, `y ≠ 0`, are neighbourhoods of `x` in a valued field. -/
theorem ball_mem_nhds (x : E) {y : E} (hy : y ≠ 0) :
    {z : E | hv.v (z - x) < hv.v y} ∈ 𝓝 x := by
  rw [Valued.mem_nhds]
  refine ⟨Units.mk0 (hv.v.restrict y) (by simpa using hy), fun z hz ↦ ?_⟩
  simpa using hz

/-- An element of the closure of a set `s` in a valued field is approximated by elements of `s` to
within every nonzero value. -/
theorem exists_valuation_sub_lt_of_mem_closure {s : Set E} {x : E} (hx : x ∈ closure s) {y : E}
    (hy : y ≠ 0) : ∃ z ∈ s, hv.v (x - z) < hv.v y := by
  obtain ⟨z, hz, hzs⟩ := mem_closure_iff_nhds.mp hx _ (ball_mem_nhds x hy)
  exact ⟨z, hzs, by rw [Valuation.map_sub_swap]; exact hz⟩

/-- In a complete valued field, let `t` be such that the powers of `w t` get below every nonzero
value. Then a sequence `f` with `w (f m - f n) ≤ w t ^ m` for `m ≤ n` converges in every closed set
that contains it, with `w (f n - l) ≤ w t ^ n` for the limit `l`. -/
theorem exists_limit_of_pow [CompleteSpace E] {t : E} (h0 : t ≠ 0)
    (hcof : ∀ y : E, y ≠ 0 → ∃ n : ℕ, hv.v t ^ n < hv.v y) {s : Set E} (hs : IsClosed s)
    (f : ℕ → E) (hfs : ∀ n, f n ∈ s) (hf : ∀ m n, m ≤ n → hv.v (f m - f n) ≤ hv.v t ^ m) :
    ∃ l ∈ s, ∀ n, hv.v (f n - l) ≤ hv.v t ^ n := by
  have hcau : Cauchy (map f atTop) := by
    rw [Valued.cauchy_iff]
    refine ⟨inferInstance, fun γ ↦ ?_⟩
    obtain ⟨y, hy⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ γ.1
    have hy' : hv.v.restrict y = γ.1 := hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact γ.ne_zero (by rw [← hy', map_zero])
    obtain ⟨N, hN⟩ := hcof y hy0
    refine ⟨f '' Set.Ici N, image_mem_map (Ici_mem_atTop N), ?_⟩
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
    rw [← hy', Valuation.restrict_lt_iff, ← sub_sub_sub_cancel_left _ _ (f N)]
    exact (hv.v.map_sub _ _).trans_lt (max_lt ((hf N m hm).trans_lt hN) ((hf N n hn).trans_lt hN))
  obtain ⟨l, hl⟩ := CompleteSpace.complete hcau
  have hlt : Tendsto f atTop (𝓝 l) := hl
  refine ⟨l, hs.mem_of_tendsto hlt (Eventually.of_forall hfs), fun n ↦ ?_⟩
  obtain ⟨m, hm, hnm⟩ :=
    ((hlt.eventually (ball_mem_nhds l (pow_ne_zero n h0))).and (eventually_ge_atTop n)).exists
  rw [← sub_add_sub_cancel _ (f m)]
  refine (hv.v.map_add _ _).trans (max_le (hf n m hnm) ?_)
  rw [← map_pow]
  exact le_of_lt hm

end Topology

section Discrete

variable {L K : Type*} [Field L] [Field K] {v : ValuationSubring L} {σ : K →+* L}
  [IsDiscreteValuationRing (v.comap σ)]

/-- Let `ϖ` be a uniformizer of the discrete valuation ring `v ∩ σ(K)`. Every nonzero element of
`v ∩ σ(K)` has the value of a power of `ϖ`. -/
theorem exists_valuation_eq_pow {ϖ : v.comap σ} (hϖ : Irreducible ϖ) {c : K} (hc : c ≠ 0)
    (hc1 : v.valuation (σ c) ≤ 1) :
    ∃ n : ℕ, v.valuation (σ c) = v.valuation (σ ϖ) ^ n := by
  have hcv : c ∈ v.comap σ := (v.valuation_le_one_iff _).mp hc1
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (x := (⟨c, hcv⟩ : v.comap σ)) (fun h ↦ hc (congrArg Subtype.val h)) hϖ
  have hu' : c = ((u : v.comap σ) : K) * (ϖ : K) ^ n := congrArg Subtype.val hu
  have hinv : ((u : v.comap σ) : K) * (((u⁻¹ : (v.comap σ)ˣ) : v.comap σ) : K) = 1 :=
    congrArg Subtype.val u.mul_inv
  have h1 : v.valuation (σ ((u : v.comap σ) : K)) ≤ 1 :=
    (v.valuation_le_one_iff _).mpr (u : v.comap σ).2
  have h2 : v.valuation (σ (((u⁻¹ : (v.comap σ)ˣ) : v.comap σ) : K)) ≤ 1 :=
    (v.valuation_le_one_iff _).mpr ((u⁻¹ : (v.comap σ)ˣ) : v.comap σ).2
  have h3 : v.valuation (σ ((u : v.comap σ) : K)) = 1 := by
    refine h1.antisymm (not_lt.mp fun hlt ↦ (mul_lt_one_of_lt_of_le hlt h2).ne ?_)
    rw [← map_mul, ← map_mul, hinv, map_one, map_one]
  exact ⟨n, by rw [hu', map_mul, map_mul, h3, one_mul, map_pow, map_pow]⟩

omit [IsDiscreteValuationRing (v.comap σ)] in
/-- A uniformizer of `v ∩ σ(K)` has value less than `1`. -/
theorem valuation_uniformizer_lt_one {ϖ : v.comap σ} (hϖ : Irreducible ϖ) :
    v.valuation (σ ϖ) < 1 := by
  refine lt_of_le_of_ne ((v.valuation_le_one_iff _).mpr ϖ.2) fun h ↦ hϖ.not_isUnit ?_
  have h0 : (ϖ : K) ≠ 0 := fun h' ↦ hϖ.ne_zero (Subtype.ext h')
  refine IsUnit.of_mul_eq_one ⟨(ϖ : K)⁻¹, ?_⟩ (Subtype.ext (mul_inv_cancel₀ h0))
  rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff, map_inv₀, map_inv₀, h,
    inv_one]

/-- If every value of `v` has a positive power that is a value on `σ(K)`, then the powers of a
uniformizer of `v ∩ σ(K)` get below every nonzero value of `v`. -/
theorem exists_pow_uniformizer_lt
    (hrank : ∀ y : L, y ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ c : K, v.valuation y ^ n = v.valuation (σ c))
    {ϖ : v.comap σ} (hϖ : Irreducible ϖ) {y : L} (hy : y ≠ 0) :
    ∃ n : ℕ, v.valuation (σ ϖ) ^ n < v.valuation y := by
  have hlt := valuation_uniformizer_lt_one hϖ
  rcases le_or_gt (v.valuation y) 1 with hy1 | hy1
  · obtain ⟨m, hm, c, hc⟩ := hrank y hy
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hc
      exact hy ((Valuation.zero_iff _).mp (eq_zero_of_pow_eq_zero hc))
    obtain ⟨k, hk⟩ := exists_valuation_eq_pow hϖ hc0 (hc ▸ pow_le_one' hy1 m)
    have hϖ0 : v.valuation (σ ϖ) ≠ 0 := by
      rw [Valuation.ne_zero_iff, map_ne_zero]
      exact fun h' ↦ hϖ.ne_zero (Subtype.ext h')
    refine ⟨k + 1, ?_⟩
    calc v.valuation (σ ϖ) ^ (k + 1) < v.valuation (σ ϖ) ^ k :=
          pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hϖ0) hlt k.lt_succ_self
      _ = v.valuation y ^ m := by rw [← hk, hc]
      _ ≤ v.valuation y := pow_le_of_le_one zero_le hy1 hm.ne'
  · exact ⟨0, by simpa using hy1⟩

end Discrete

end SectionConjecture.Standard.CompletionClosure
