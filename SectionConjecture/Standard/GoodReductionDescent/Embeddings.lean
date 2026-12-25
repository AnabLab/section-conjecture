import SectionConjecture.Standard.InertiaFieldRing
import SectionConjecture.Foundations.RankOneValuation

/-!
# Embeddings of a finite subextension of the inertia field

Let `W` be a valuation subring of an algebraic closure `Ω` of `k`, `T` its inertia field
(`Standard.inertiaField`) and `E ⊆ T` finite over `k`. An embedding `τ : E → Ω` over `k` is *good*
if `τ⁻¹(W) = W ∩ E`.

* `exists_algEquiv_of_good`: a good embedding extends to an automorphism of `Ω / k` that
  preserves `W`.
* `eq_of_forall_valuation_sub_lt`: an automorphism that preserves `W` and acts trivially on the
  residue field of `W ∩ E` is the identity on `E`.
* `exists_isUnit_det`: hence the residues of the good embeddings are linearly independent.
* `exists_separator`: some `e ∈ E` is a unit of `W ∩ E`, while `τ e` is a nonunit of `W` for
  every embedding `τ` that is not good.

These are the inputs of the descent of lattices in `GoodReductionDescent/Lattice.lean`. The
conjugates of `E` need not lie in `T`: the inertia group of `W` is not normal in `Aut(Ω / k)`.
-/

noncomputable section

open IsLocalRing ValuationSubring
open scoped Pointwise

namespace SectionConjecture.Standard.GoodReductionDescent

open InertiaFieldUnramified

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

local notation "𝒮" => separableClosure k Ω

/-- An embedding `τ : E → Ω` over `k` is good for `W` if `τ⁻¹(W) = W ∩ E`. -/
def IsGood (W : ValuationSubring Ω) {E : IntermediateField k Ω} (τ : E →ₐ[k] Ω) : Prop :=
  ∀ x : E, τ x ∈ W ↔ (x : Ω) ∈ W

/-- An automorphism of `Ω / k` that preserves `W ∩ K^s` preserves `W`. -/
theorem mem_iff_of_separableClosure [Algebra.IsAlgebraic k Ω] {W : ValuationSubring Ω}
    (τ : Ω ≃ₐ[k] Ω) (h : ∀ y : 𝒮, τ y ∈ W ↔ (y : Ω) ∈ W) (y : Ω) : τ y ∈ W ↔ y ∈ W := by
  set q := ringExpChar 𝒮
  have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap 𝒮 Ω).injective q
  have hmem (z : Ω) (n : ℕ) : z ^ q ^ n ∈ W ↔ z ∈ W := by
    rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_pow]
    refine ⟨fun h ↦ not_lt.mp fun hlt ↦ ?_, fun h ↦ pow_le_one₀ zero_le h⟩
    exact (not_lt.mpr h) (one_lt_pow₀ hlt (pow_ne_zero n (expChar_pos Ω q).ne'))
  obtain ⟨n, s, hs⟩ := IsPurelyInseparable.pow_mem 𝒮 q y
  have hs' : (s : Ω) = y ^ q ^ n := hs
  rw [← hmem (τ y) n, ← map_pow, ← hs', h, hs', hmem]

variable [IsAlgClosure k Ω]

/-- A good embedding of a separable subextension extends to an automorphism that preserves `W`. -/
theorem exists_algEquiv_of_good (W : ValuationSubring Ω) {E : IntermediateField k Ω}
    (hE : E ≤ 𝒮) (τ : E →ₐ[k] Ω) (hτ : IsGood W τ) :
    ∃ σ : Ω ≃ₐ[k] Ω, (∀ y, σ y ∈ W ↔ y ∈ W) ∧ ∀ x : E, σ x = τ x := by
  have : Normal k Ω := IsAlgClosure.normal k Ω
  have : Algebra.IsAlgebraic k Ω := IsAlgClosure.isAlgebraic
  let σ₀ : Ω ≃ₐ[k] Ω := AlgEquiv.ofBijective (τ.liftNormal Ω)
    (Algebra.IsAlgebraic.algHom_bijective _)
  have hσ₀ (x : E) : σ₀ x = τ x := τ.liftNormal_commutes Ω x
  let M : IntermediateField k 𝒮 := E.comap (𝒮).val
  set WS := W.comap (algebraMap 𝒮 Ω)
  let s₀ : Gal(𝒮/k) := AlgEquiv.restrictNormalHom 𝒮 σ₀
  have hs₀ (z : 𝒮) : ((s₀ z : 𝒮) : Ω) = σ₀ z := AlgEquiv.restrictNormalHom_apply 𝒮 σ₀ z
  have hs₀W (z : 𝒮) : s₀ z ∈ WS ↔ z ∈ s₀⁻¹ • WS := by
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def]
  have hcomap : WS.comap (algebraMap M 𝒮) = (s₀⁻¹ • WS).comap (algebraMap M 𝒮) := by
    ext y
    change ((y : 𝒮) : Ω) ∈ W ↔ (y : 𝒮) ∈ s₀⁻¹ • WS
    rw [← hs₀W]
    change _ ↔ ((s₀ y : 𝒮) : Ω) ∈ W
    rw [hs₀, hσ₀ ⟨((y : 𝒮) : Ω), y.2⟩]
    exact (hτ ⟨((y : 𝒮) : Ω), y.2⟩).symm
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_comap_eq hcomap
  obtain ⟨σ₁, hσ₁⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := 𝒮) Ω
    (s₀ * ρ.restrictScalars k)
  have hσ₁' (z : 𝒮) : σ₁ z = ((s₀ (ρ z) : 𝒮) : Ω) := by
    have h := AlgEquiv.restrictNormalHom_apply 𝒮 σ₁ z
    rw [hσ₁] at h
    exact h.symm
  refine ⟨σ₁, mem_iff_of_separableClosure σ₁ fun z ↦ ?_, fun x ↦ ?_⟩
  · rw [hσ₁']
    change s₀ (ρ z) ∈ WS ↔ z ∈ WS
    rw [hs₀W, ← hρ, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
      AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · have hx := hσ₁' ⟨x, hE x.2⟩
    have hc : ρ ⟨x, hE x.2⟩ = ⟨x, hE x.2⟩ := ρ.commutes (⟨⟨x, hE x.2⟩, x.2⟩ : M)
    rw [hc, hs₀] at hx
    exact hx.trans (hσ₀ x)

/-- An automorphism that preserves `W` and acts trivially on the residue field of `W ∩ E`, for a
subfield `E` of the inertia field, is the identity on `E`. -/
theorem eq_of_forall_valuation_sub_lt (W : ValuationSubring Ω) {E : IntermediateField k Ω}
    (hE : E ≤ inertiaField k W) (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ y, σ y ∈ W ↔ y ∈ W)
    (h : ∀ x ∈ E, x ∈ W → W.valuation (σ x - x) < 1) {x : Ω} (hx : x ∈ E) : σ x = x := by
  have : Normal k Ω := IsAlgClosure.normal k Ω
  have : Algebra.IsAlgebraic k Ω := IsAlgClosure.isAlgebraic
  let M : IntermediateField k 𝒮 := E.comap (𝒮).val
  set WS := W.comap (algebraMap 𝒮 Ω)
  have hnu (z : 𝒮) : WS.valuation z < 1 ↔ W.valuation (z : Ω) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, FundamentalInequality.mem_nonunits_comap,
      ValuationSubring.mem_nonunits_iff]
    rfl
  let s : Gal(𝒮/k) := AlgEquiv.restrictNormalHom 𝒮 σ
  have hs (z : 𝒮) : ((s z : 𝒮) : Ω) = σ z := AlgEquiv.restrictNormalHom_apply 𝒮 σ z
  have hsW (z : 𝒮) : s z ∈ WS ↔ z ∈ WS := by
    change ((s z : 𝒮) : Ω) ∈ W ↔ _
    rw [hs]
    exact hσ z
  obtain ⟨t, htI, htM⟩ := exists_mem_inertiaSubgroup_inv_mul_mem_fixingSubgroup_of_isGalois M WS
    s (mem_decompositionSubgroup_of_forall_iff hsW) fun z hz hzW ↦ by
      rw [ValuationSubring.mem_nonunits_iff, hnu]
      have := h z hz hzW
      rw [← hs] at this
      exact this
  have hxS : x ∈ 𝒮 := (hE hx).2
  have htx : (t : Gal(𝒮/k)) ⟨x, hxS⟩ = s ⟨x, hxS⟩ := by
    have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp htM ⟨x, hxS⟩ hx
    rwa [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at h
  obtain ⟨t', ht'⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := 𝒮) Ω
    (t : Gal(𝒮/k))
  have ht's (z : 𝒮) : t' (z : Ω) = ((t : Gal(𝒮/k)) z : Ω) := by
    rw [← ht']
    exact (AlgEquiv.restrictNormalHom_apply 𝒮 t' z).symm
  have hI := (mem_inertiaSubgroup_map_iff (V := WS)).mp ⟨t, htI, rfl⟩
  have ht'I := mem_inertiaSubgroup_map_of_separableClosure (W := W) t'
    (fun z ↦ by rw [ht's]; exact hI.1 z) fun z hz ↦ by
      rw [ht's]
      exact (hnu _).mp (hI.2 z hz)
  have hfix : t' x = x := (IntermediateField.mem_fixedField_iff _ _).mp (hE hx).1 t' ht'I
  rw [← hs ⟨x, hxS⟩, ← htx, ← ht's]
  exact hfix

omit [IsAlgClosure k Ω] in
/-- An automorphism that preserves `W` maps the inertia field of `W` to itself. -/
theorem map_mem_inertiaField (W : ValuationSubring Ω) (σ : Ω ≃ₐ[k] Ω)
    (hσ : ∀ y, σ y ∈ W ↔ y ∈ W) {x : Ω} (hx : x ∈ inertiaField k W) :
    σ x ∈ inertiaField k W := by
  have hσ' (y : Ω) : σ.symm y ∈ W ↔ y ∈ W := by rw [← hσ, AlgEquiv.apply_symm_apply]
  have hunit {z : Ω} (hz : W.valuation z < 1) : W.valuation (σ.symm z) < 1 := by
    rcases eq_or_ne z 0 with rfl | hz0
    · rwa [map_zero]
    rw [← not_le] at hz ⊢
    intro h
    refine hz ?_
    have h' : (σ.symm z)⁻¹ ∈ W := by
      rw [← W.valuation_le_one_iff, map_inv₀]
      exact inv_le_one_of_one_le₀ h
    rw [← map_inv₀, hσ', ← W.valuation_le_one_iff, map_inv₀] at h'
    exact (inv_le_one₀ (W.valuation.pos_iff.mpr hz0)).mp h'
  refine ⟨(IntermediateField.mem_fixedField_iff _ _).mpr fun τ hτ ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := mem_inertiaSubgroup_map_iff.mp hτ
    have hmem : σ⁻¹ * τ * σ ∈
        (W.inertiaSubgroup k).map (W.decompositionSubgroup k).subtype := by
      refine mem_inertiaSubgroup_map_iff.mpr ⟨fun y ↦ ?_, fun y hy ↦ ?_⟩
      · change σ.symm (τ (σ y)) ∈ W ↔ _
        rw [hσ', h1, hσ]
      · change W.valuation (σ.symm (τ (σ y)) - y) < 1
        have := hunit (h2 (σ y) ((hσ y).mpr hy))
        rwa [map_sub, AlgEquiv.symm_apply_apply] at this
    have h := (IntermediateField.mem_fixedField_iff _ _).mp hx.1 _ hmem
    change σ.symm (τ (σ x)) = x at h
    rwa [AlgEquiv.symm_apply_eq] at h
  · exact mem_separableClosure_iff.mpr
      (IsSeparable.map (σ : Ω →ₐ[k] Ω) σ.injective (mem_separableClosure_iff.mp hx.2))

/-- The powers of a nonunit of `W` are divisible by any nonzero element of `k`: the valuation
ring `W ∩ k` is discrete and `Ω` is algebraic over `k`. -/
theorem exists_forall_pow_div_mem (W : ValuationSubring Ω)
    [IsDiscreteValuationRing (W.comap (algebraMap k Ω))] {y : Ω} (hy : W.valuation y < 1)
    {d : k} (hd : d ≠ 0) : ∃ N, ∀ n ≥ N, y ^ n * (algebraMap k Ω d)⁻¹ ∈ W := by
  have : Algebra.IsAlgebraic k Ω := IsAlgClosure.isAlgebraic
  suffices h : ∃ N, W.valuation y ^ N ≤ W.valuation (algebraMap k Ω d) by
    obtain ⟨N, hN⟩ := h
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd' : 0 < W.valuation (algebraMap k Ω d) :=
      W.valuation.pos_iff.mpr ((map_ne_zero _).mpr hd)
    rw [← W.valuation_le_one_iff, map_mul, map_inv₀, map_pow, ← div_eq_mul_inv,
      div_le_one₀ hd']
    exact (pow_le_pow_of_le_one zero_le hy.le hn).trans hN
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨1, by rw [map_zero, pow_one]; exact zero_le⟩
  -- a power of `y` has the value of an element `a` of `k`
  obtain ⟨m, a, ha0, ha⟩ : ∃ (m : ℕ) (a : k), a ≠ 0 ∧
      W.valuation (algebraMap k Ω a) = W.valuation y ^ m ∧ 0 < m := by
    obtain ⟨q, hq, hqy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k) y
    obtain ⟨i, j, hij, hi, hj, h⟩ := exists_valuation_coeff_eq_mul_pow W.valuation
      ((Polynomial.map_ne_zero_iff (algebraMap k Ω).injective).mpr hq) hy0
      (by rwa [Polynomial.eval_map_algebraMap])
    rw [Polynomial.coeff_map] at hi hj h
    rw [Polynomial.coeff_map] at h
    refine ⟨j - i, q.coeff i / q.coeff j,
      div_ne_zero (fun h0 ↦ hi (by rw [h0, map_zero])) (fun h0 ↦ hj (by rw [h0, map_zero])),
      ?_, Nat.sub_pos_of_lt hij⟩
    rw [map_div₀, map_div₀, h, mul_div_cancel_left₀ _ ((Valuation.ne_zero_iff _).mpr hj)]
  set O := W.comap (algebraMap k Ω)
  have haO : a ∈ O := by
    change algebraMap k Ω a ∈ W
    rw [← W.valuation_le_one_iff, ha.1]
    exact pow_le_one₀ zero_le hy.le
  have ham : (⟨a, haO⟩ : O) ∈ maximalIdeal O := by
    rw [← ValuationSubring.coe_mem_nonunits_iff, FundamentalInequality.mem_nonunits_comap,
      ValuationSubring.mem_nonunits_iff, ha.1]
    exact pow_lt_one₀ zero_le hy ha.2.ne'
  rcases O.mem_or_inv_mem d with hdO | hdO
  · have hd0 : (⟨d, hdO⟩ : O) ≠ 0 := fun h ↦ hd (congrArg Subtype.val h)
    obtain ⟨n, hn⟩ : ∃ n, (⟨a, haO⟩ : O) ^ n ∈ Ideal.span {(⟨d, hdO⟩ : O)} := by
      obtain ⟨n, hn⟩ := (IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
        (s := Ideal.span {(⟨d, hdO⟩ : O)}) (by simpa using hd0)
        (IsDiscreteValuationRing.exists_irreducible O).choose_spec)
      refine ⟨n, ?_⟩
      rw [hn, ← Ideal.span_singleton_pow,
        ← (IsDiscreteValuationRing.exists_irreducible O).choose_spec.maximalIdeal_eq]
      exact Ideal.pow_mem_pow ham n
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hn
    have hb' : a ^ n = d * b := congrArg Subtype.val hb
    have hbW : W.valuation (algebraMap k Ω b) ≤ 1 := (W.valuation_le_one_iff _).mpr b.2
    refine ⟨m * n, ?_⟩
    rw [pow_mul, ← ha.1, ← map_pow, ← map_pow, hb', map_mul, map_mul]
    exact mul_le_of_le_one_right' hbW
  · refine ⟨0, ?_⟩
    have h : W.valuation (algebraMap k Ω d⁻¹) ≤ 1 := (W.valuation_le_one_iff _).mpr hdO
    rwa [map_inv₀, map_inv₀, inv_le_one₀
      (W.valuation.pos_iff.mpr ((map_ne_zero _).mpr hd))] at h

/-- Every element of `Ω` has a nonzero multiple by an element of `k` in `W`. -/
theorem exists_smul_mem (W : ValuationSubring Ω)
    [IsDiscreteValuationRing (W.comap (algebraMap k Ω))] (z : Ω) :
    ∃ a : k, a ≠ 0 ∧ algebraMap k Ω a * z ∈ W := by
  have : Algebra.IsAlgebraic k Ω := IsAlgClosure.isAlgebraic
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (W.comap (algebraMap k Ω))
  have hπ0 : (π : k) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hπ1 : W.valuation (algebraMap k Ω π) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ← FundamentalInequality.mem_nonunits_comap,
      ValuationSubring.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff]
    exact hπ.not_isUnit
  rcases W.mem_or_inv_mem z with hz | hz
  · exact ⟨1, one_ne_zero, by rwa [map_one, one_mul]⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨1, one_ne_zero, by rw [mul_zero]; exact W.zero_mem⟩
  -- the value of a power of `z` is that of an element `a` of `k`
  obtain ⟨q, hq, hqy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k) z
  obtain ⟨i, j, hij, hi, hj, h⟩ := exists_valuation_coeff_eq_mul_pow W.valuation
    ((Polynomial.map_ne_zero_iff (algebraMap k Ω).injective).mpr hq) hz0
    (by rwa [Polynomial.eval_map_algebraMap])
  rw [Polynomial.coeff_map] at hi hj h
  rw [Polynomial.coeff_map] at h
  have hi0 : q.coeff i ≠ 0 := fun h0 ↦ hi (by rw [h0, map_zero])
  have hj0 : q.coeff j ≠ 0 := fun h0 ↦ hj (by rw [h0, map_zero])
  obtain ⟨N, hN⟩ := exists_forall_pow_div_mem W hπ1 (div_ne_zero hj0 hi0)
  refine ⟨(π : k) ^ N, pow_ne_zero _ hπ0, ?_⟩
  have hzj : W.valuation z ^ (j - i) = W.valuation (algebraMap k Ω (q.coeff j / q.coeff i))⁻¹ := by
    rw [map_div₀, inv_div, map_div₀, h, mul_div_cancel_left₀ _ ((Valuation.ne_zero_iff _).mpr hj)]
  have h1 := (W.valuation_le_one_iff _).mpr (hN N le_rfl)
  rw [map_mul, ← hzj, map_pow] at h1
  rw [← W.valuation_le_one_iff, map_mul, map_pow, map_pow]
  refine (pow_le_one_iff_of_nonneg zero_le (Nat.sub_pos_of_lt hij).ne').mp ?_
  rw [mul_pow]
  refine (mul_le_mul_left ?_ _).trans h1
  exact pow_le_of_le_one zero_le (pow_le_one₀ zero_le hπ1.le) (Nat.sub_pos_of_lt hij).ne'

/-- **Separating the good embeddings from the others.** For `E / k` finite there is `e ∈ E`, a
unit of `W ∩ E`, with `τ e` a nonunit of `W` for every embedding `τ : E → Ω` that is not good. -/
theorem exists_separator (W : ValuationSubring Ω) (E : IntermediateField k Ω)
    [FiniteDimensional k E] :
    ∃ e : E, W.valuation (e : Ω) = 1 ∧
      ∀ τ : E →ₐ[k] Ω, ¬ IsGood W τ → W.valuation (τ e) < 1 := by
  classical
  set O := W.comap (algebraMap k Ω)
  let w (τ : E →ₐ[k] Ω) : ValuationSubring E := W.comap (τ : E →+* Ω)
  have hw (τ) : (w τ).comap (algebraMap k E) = O := by
    ext x
    change τ (algebraMap k E x) ∈ W ↔ algebraMap k Ω x ∈ W
    rw [τ.commutes]
  have hnu (τ) (x : E) : x ∈ (w τ).nonunits ↔ W.valuation (τ x) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff]
    simp only [w, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero,
      map_inv₀, AlgHom.coe_toRingHom]
  let P (τ) := FundamentalInequality.closureIdeal (hw τ)
  have hP (τ) : (P τ).IsMaximal := FundamentalInequality.isMaximal_closureIdeal (hw τ)
  have hsep (τ) (hτ : ¬ IsGood W τ) : ∃ b, b ∈ P τ ∧ b ∉ P E.val := by
    by_contra! h
    have heq : P τ = P E.val := (hP τ).eq_of_le (hP E.val).ne_top h
    refine hτ fun x ↦ ?_
    have h1 := FundamentalInequality.le_of_closureIdeal_eq (hw τ) (hw E.val) heq
    have h2 := FundamentalInequality.le_of_closureIdeal_eq (hw E.val) (hw τ) heq.symm
    exact ⟨fun hx ↦ h1 hx, fun hx ↦ h2 hx⟩
  let b (τ) : integralClosure O E :=
    if h : IsGood W τ then 1 else (hsep τ h).choose
  have hb (τ) : b τ ∉ P E.val := by
    by_cases h : IsGood W τ
    · simp only [b, dite_eq_left h]
      exact fun h1 ↦ (hP E.val).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    · simp only [b, dite_eq_right h]
      exact (hsep τ h).choose_spec.2
  have hb' (τ) (h : ¬ IsGood W τ) : b τ ∈ P τ := by
    simp only [b, dite_eq_right h]
    exact (hsep τ h).choose_spec.1
  let e : integralClosure O E := ∏ τ : E →ₐ[k] Ω, b τ
  have he : e ∉ P E.val := fun h ↦ by
    obtain ⟨τ, -, hτ⟩ := ((hP E.val).isPrime.prod_mem_iff).mp h
    exact hb τ hτ
  refine ⟨e, ?_, fun τ hτ ↦ ?_⟩
  · rw [FundamentalInequality.mem_closureIdeal, hnu, not_lt] at he
    refine le_antisymm ((W.valuation_le_one_iff _).mpr ?_) he
    exact FundamentalInequality.mem_of_isIntegral (hw E.val) e.2
  · rw [← hnu, ← FundamentalInequality.mem_closureIdeal (hw τ)]
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem b (Finset.mem_univ τ)) (hb' τ hτ)

/-- Linearly independent functions `f₁, …, fₙ` have a nonzero determinant `det (fᵢ(cⱼ))`. -/
theorem exists_det_ne_zero {F X ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {f : ι → X → F} (hf : LinearIndependent F f) :
    ∃ c : ι → X, (Matrix.of fun i j ↦ f i (c j)).det ≠ 0 := by
  let v (x : X) : ι → F := fun i ↦ f i x
  have hspan : Submodule.span F (Set.range v) = ⊤ := by
    by_contra h
    obtain ⟨φ, hφ, hφv⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    refine hφ ?_
    have hφ' (x : X) : ∑ i, φ (Pi.single i 1) * f i x = 0 := by
      have h1 : φ (v x) = 0 := hφv (Submodule.subset_span ⟨x, rfl⟩)
      rw [← Finset.univ_sum_single (v x), map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (Pi.single i (v x i) : ι → F) = v x i • Pi.single i 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
    have := Fintype.linearIndependent_iff.mp hf (fun i ↦ φ (Pi.single i 1))
      (funext fun x ↦ by simpa using hφ' x)
    exact LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring (this i)
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent F (Set.range v)
  let B : Module.Basis s F (ι → F) := .mk hli (by rw [Subtype.range_coe, hsp, hspan])
  let e : ι ≃ s := (Pi.basisFun F ι).indexEquiv B
  choose c hc using fun j : ι ↦ hs (e j).2
  refine ⟨c, ?_⟩
  have hu : LinearIndependent F (Matrix.of fun i j ↦ f i (c j)).col := by
    have : (Matrix.of fun i j ↦ f i (c j)).col = fun j ↦ ((e j : s) : ι → F) := by
      funext j i
      exact congrFun (hc j) i
    rw [this]
    exact hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hu)).ne_zero

/-- **The good embeddings of `E ⊆ T` are independent modulo `𝔪_W`**: `W ∩ E` contains elements
`c_τ`, one for each good embedding, such that `det (τ(c_τ'))` is a unit of `W`. -/
theorem exists_valuation_det_eq_one (W : ValuationSubring Ω) {E : IntermediateField k Ω}
    [FiniteDimensional k E] (hE : E ≤ inertiaField k W) [Fintype {τ : E →ₐ[k] Ω // IsGood W τ}]
    [DecidableEq {τ : E →ₐ[k] Ω // IsGood W τ}] :
    ∃ c : {τ : E →ₐ[k] Ω // IsGood W τ} → E, (∀ j, (c j : Ω) ∈ W) ∧
      W.valuation (Matrix.of fun (i j : {τ : E →ₐ[k] Ω // IsGood W τ}) ↦ i.1 (c j)).det = 1 := by
  let w : ValuationSubring E := W.comap (algebraMap E Ω)
  let r (i : {τ : E →ₐ[k] Ω // IsGood W τ}) : w →+* W :=
    ((i.1 : E →+* Ω).comp w.subtype).codRestrict W.toSubring fun x ↦ (i.2 x).mpr x.2
  let χ (i : {τ : E →ₐ[k] Ω // IsGood W τ}) : w →* ResidueField W :=
    ((residue W).comp (r i) : w →+* ResidueField W)
  have hχ : Function.Injective χ := by
    intro i j hij
    obtain ⟨σ, hσ, hσi⟩ := exists_algEquiv_of_good W (hE.trans inf_le_right) i.1 i.2
    obtain ⟨ρ, hρ, hρj⟩ := exists_algEquiv_of_good W (hE.trans inf_le_right) j.1 j.2
    have hρ' (y : Ω) : ρ.symm y ∈ W ↔ y ∈ W := by rw [← hρ, AlgEquiv.apply_symm_apply]
    have hlt {z : Ω} (hz : W.valuation z < 1) : W.valuation (ρ.symm z) < 1 := by
      rcases eq_or_ne z 0 with rfl | hz0
      · rwa [map_zero]
      rw [← not_le] at hz ⊢
      intro h
      refine hz ?_
      have h' : (ρ.symm z)⁻¹ ∈ W := by
        rw [← W.valuation_le_one_iff, map_inv₀]
        exact inv_le_one_of_one_le₀ h
      rw [← map_inv₀, hρ', ← W.valuation_le_one_iff, map_inv₀] at h'
      exact (inv_le_one₀ (W.valuation.pos_iff.mpr hz0)).mp h'
    have hfix (x : E) : ρ.symm (σ x) = x := by
      refine eq_of_forall_valuation_sub_lt W hE (σ.trans ρ.symm)
        (fun y ↦ (hρ' _).trans (hσ y)) (fun x hx hxW ↦ ?_) x.2
      have h : residue W (r i ⟨⟨x, hx⟩, hxW⟩) = residue W (r j ⟨⟨x, hx⟩, hxW⟩) :=
        DFunLike.congr_fun hij _
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
        at h
      have h' : W.valuation (σ x - ρ x) < 1 := by
        rw [hσi ⟨x, hx⟩, hρj ⟨x, hx⟩]
        exact h
      have := hlt h'
      rwa [map_sub, AlgEquiv.symm_apply_apply] at this
    refine Subtype.ext (AlgHom.ext fun x ↦ ?_)
    rw [← hσi, ← hρj, ← hfix x, AlgEquiv.apply_symm_apply, hfix]
  obtain ⟨c, hc⟩ := exists_det_ne_zero ((linearIndependent_monoidHom w (ResidueField W)).comp χ hχ)
  refine ⟨fun j ↦ c j, fun j ↦ (c j).2, ?_⟩
  let D : W := (Matrix.of fun (i j : {τ : E →ₐ[k] Ω // IsGood W τ}) ↦ r i (c j)).det
  have hD : ((D : W) : Ω) =
      (Matrix.of fun (i j : {τ : E →ₐ[k] Ω // IsGood W τ}) ↦ i.1 (c j)).det :=
    RingHom.map_det W.subtype _
  have hD' : residue W D ≠ 0 := by
    have h : residue W D = _ := RingHom.map_det (residue W) _
    rw [h]
    exact hc
  rw [← hD]
  refine le_antisymm ((W.valuation_le_one_iff _).mpr D.2) (not_lt.mp fun h ↦ hD' ?_)
  rwa [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

end SectionConjecture.Standard.GoodReductionDescent
