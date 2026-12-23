import SectionConjecture.Curves.Pi1

/-!
# The decomposition group of a rational place maps onto `G_K`

Let `P` be a rational place of `F/K` and `W` a place of `Ω` over `P`. We show:
* `exists_residue_eq_of_liesOver`: the residue field of `W` is the image of `K̄ ⊆ W`;
* `exists_mem_decompositionSubgroup_res_eq`: restriction to `K̄` maps the decomposition group
  `D_W` onto `G_K`.

For the second, let `B ⊆ Ω` be the ring of elements lying in every valuation subring that
contains `O_P` (the integral closure of `O_P`), and `𝔔 = m_W ∩ B`. Mathlib's profinite
surjectivity theorem `Ideal.Quotient.stabilizerHom_surjective_of_profinite` lifts `g ∈ G_K`,
seen as an automorphism of `B/𝔔 = K̄`, to the stabilizer of `𝔔`. This stabilizer lies in
`D_W`: by Gauss's lemma for Krull valuations (`isGaussNorm_C_mul_prod`), every `x ∈ W` is a
quotient of elements of `B` with denominator outside `𝔔` (`exists_denominator`).
-/

noncomputable section

namespace SectionConjecture

open ValuationSubring IsLocalRing
open scoped Pointwise

variable {K F : Type} [Field K] [Field F] [Algebra K F]

namespace Place

/-- `ord_P 1 = 0`. -/
theorem ord_one (P : Place K F) : P.ord 1 = 0 := by
  simpa using P.ord_algebraMap 1

/-- `ord_P x⁻¹ = -ord_P x` for `x ≠ 0`. -/
theorem ord_inv (P : Place K F) {x : F} (hx : x ≠ 0) : P.ord x⁻¹ = -P.ord x := by
  have := P.ord_mul (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, P.ord_one] at this
  omega

/-- `ord_P (-x) = ord_P x`. -/
theorem ord_neg (P : Place K F) (x : F) : P.ord (-x) = P.ord x := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 : P.ord (-1) = 0 := by
    have := P.ord_mul (x := -1) (y := -1) (by simp) (by simp)
    rw [neg_one_mul, neg_neg, P.ord_one] at this
    omega
  rw [← neg_one_mul, P.ord_mul (by simp) hx, h1, zero_add]

/-- The valuation ring `O_P = {x | x = 0 ∨ 0 ≤ ord_P x}` of a place, as a valuation subring
of `F`. -/
def valuationSubring (P : Place K F) : ValuationSubring F where
  carrier := {x | x = 0 ∨ 0 ≤ P.ord x}
  zero_mem' := .inl rfl
  one_mem' := .inr P.ord_one.ge
  add_mem' := P.intSubmodule.add_mem
  mul_mem' := by
    intro x y hx hy
    by_cases h0 : x = 0 ∨ y = 0
    · rcases h0 with rfl | rfl <;> simp
    push Not at h0
    exact .inr (by
      rw [P.ord_mul h0.1 h0.2]
      exact add_nonneg (hx.resolve_left h0.1) (hy.resolve_left h0.2))
  neg_mem' := by
    intro x hx
    rcases hx with rfl | hx
    · simp
    · exact .inr (by rwa [P.ord_neg])
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x = 0
    · exact .inl (.inl hx)
    by_cases h : 0 ≤ P.ord x
    · exact .inl (.inr h)
    · exact .inr (.inr (by rw [P.ord_inv hx]; omega))

/-- Membership in `O_P`. -/
theorem mem_valuationSubring_iff (P : Place K F) {x : F} :
    x ∈ P.valuationSubring ↔ x = 0 ∨ 0 ≤ P.ord x :=
  Iff.rfl

end Place

variable (K F) in
/-- `res σ` acts on `K̄ ⊆ Ω` as `σ`. -/
theorem res_apply_coe (σ : Gal(Ω F / F)) (c : Kbar K F) : (res K F σ c : Ω F) = σ c :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) (Kbar K F) c

/-- The constants `K` lie in every place of `Ω` over a place of `F/K`. -/
theorem algebraMap_mem_of_liesOver {Q : Place K F} {W : ValuationSubring (Ω F)}
    (hW : LiesOver K F W Q) (a : K) : algebraMap K (Ω F) a ∈ W := by
  rw [IsScalarTower.algebraMap_apply K F (Ω F), hW]
  exact .inr (Q.ord_algebraMap a).ge

/-- The constants `K̄` lie in every place of `Ω` over a place of `F/K`: they are integral over
`K ⊆ W`, and valuation rings are integrally closed. -/
theorem coe_mem_of_liesOver {Q : Place K F} {W : ValuationSubring (Ω F)}
    (hW : LiesOver K F W Q) (c : Kbar K F) : (c : Ω F) ∈ W := by
  have hc : IsIntegral K (c : Ω F) := (mem_algebraicClosure_iff.mp c.2).isIntegral
  let φ : K →+* W.toSubring :=
    (algebraMap K (Ω F)).codRestrict W.toSubring (algebraMap_mem_of_liesOver hW)
  have := IsIntegral.map_of_comp_eq φ (RingHom.id (Ω F)) (RingHom.ext fun _ => rfl) hc
  exact LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring this

/-- At a rational place `P`, every element of `O_P` is congruent modulo `m_P` to a constant. -/
theorem exists_sub_mem_maxSubmodule {P : Place K F} (hP : P.IsRational) {a : F}
    (ha : a ∈ P.valuationSubring) : ∃ k : K, a - algebraMap K F k ∈ P.maxSubmodule := by
  have h1 : (1 : F) ∈ P.intSubmodule := .inr P.ord_one.ge
  have hne : (Submodule.Quotient.mk ⟨1, h1⟩ :
      P.intSubmodule ⧸ P.maxSubmodule.comap P.intSubmodule.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    rintro (h | h)
    · exact one_ne_zero h
    · rw [Submodule.subtype_apply, P.ord_one] at h
      exact lt_irrefl _ h
  obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hP (Submodule.Quotient.mk ⟨a, ha⟩)
  refine ⟨k, ?_⟩
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at hk
  simpa [Algebra.smul_def] using hk

/-- For `W` over `P`, an element of `F` lies in `W` exactly when it lies in `O_P`. -/
theorem valuation_le_one_iff_of_liesOver {P : Place K F} {W : ValuationSubring (Ω F)}
    (hW : LiesOver K F W P) (a : F) :
    W.valuation (algebraMap F (Ω F) a) ≤ 1 ↔ a ∈ P.valuationSubring := by
  rw [W.valuation_le_one_iff, hW]
  rfl

/-- For `W` over `P`, elements of `m_P` lie in `m_W`. -/
theorem valuation_lt_one_of_mem_maxSubmodule {P : Place K F} {W : ValuationSubring (Ω F)}
    (hW : LiesOver K F W P) {a : F} (ha : a ∈ P.maxSubmodule) :
    W.valuation (algebraMap F (Ω F) a) < 1 := by
  rcases ha with rfl | ha
  · simp
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [P.ord_zero] at ha
  have : ¬ W.valuation (algebraMap F (Ω F) a⁻¹) ≤ 1 := by
    rw [valuation_le_one_iff_of_liesOver hW]
    rintro (h | h)
    · exact inv_ne_zero ha0 h
    · rw [P.ord_inv ha0] at h
      omega
  rw [map_inv₀, map_inv₀, not_le] at this
  exact (one_lt_inv_iff₀.mp this).2

/-- For a place `W` of `Ω` over a rational place `P` of `F/K`, the residue field of `W` is the
image of `K̄ ⊆ W`: every `x ∈ W` is congruent modulo `m_W` to a constant.

Proof: normalize the minimal polynomial of `x` over `F` to have coefficients in `O_P`, one of
them `1`; reducing the coefficients to `K` (as `κ(P) = K`) gives a nonzero `q ∈ K[X]` with
`q(x) ∈ m_W`. Over `Ω`, `q` is a product of linear factors `X - c` with `c ∈ K̄ ⊆ W`, so one of
them satisfies `x - c ∈ m_W`. -/
theorem exists_residue_eq_of_liesOver {P : Place K F} (hP : P.IsRational)
    {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P) (x : W) :
    ∃ c : Kbar K F, ∃ hc : (c : Ω F) ∈ W, residue W x = residue W ⟨c, hc⟩ := by
  classical
  set v := W.valuation
  have hF_le := valuation_le_one_iff_of_liesOver hW
  have hF_lt := fun a => valuation_lt_one_of_mem_maxSubmodule (a := a) hW
  obtain ⟨x, hxW⟩ := x
  have hxv : v x ≤ 1 := (W.valuation_le_one_iff x).mpr hxW
  set p := minpoly F x
  have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  obtain ⟨j, hj, hjmax⟩ := p.support.exists_max_image
    (fun i => v (algebraMap F (Ω F) (p.coeff i))) (Polynomial.nonempty_support_iff.mpr hp0)
  have haj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  set b : ℕ → F := fun i => p.coeff i / p.coeff j
  have hb : ∀ i, b i ∈ P.valuationSubring := by
    intro i
    rw [← hF_le, map_div₀, map_div₀]
    by_cases hi : i ∈ p.support
    · exact div_le_one_of_le₀ (hjmax i hi) zero_le
    · rw [Polynomial.notMem_support_iff.mp hi]
      simp
  choose k hk using fun i => exists_sub_mem_maxSubmodule hP (hb i)
  set n := p.natDegree + 1
  set q : Polynomial K := ∑ i ∈ Finset.range n, Polynomial.C (k i) * Polynomial.X ^ i
  have hjn : j ∈ Finset.range n :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))
  have hqj : q.coeff j = k j := by
    simp [q, Polynomial.finsetSum_coeff, hjn]
  have hkj : k j ≠ 0 := by
    intro h
    have := hk j
    rw [h, map_zero, sub_zero] at this
    rcases this with h' | h'
    · exact (div_ne_zero haj haj) h'
    · rw [show b j = 1 from div_self haj, P.ord_one] at h'
      exact lt_irrefl _ h'
  have hq0 : q ≠ 0 := fun h => hkj (by rw [← hqj, h, Polynomial.coeff_zero])
  have hsum : ∑ i ∈ Finset.range n, algebraMap F (Ω F) (b i) * x ^ i = 0 := by
    have h := minpoly.aeval F x
    rw [Polynomial.aeval_eq_sum_range] at h
    simp only [b, map_div₀, div_mul_eq_mul_div, ← Finset.sum_div, Algebra.smul_def] at h ⊢
    rw [h, zero_div]
  have hqx : v (Polynomial.aeval x q) < 1 := by
    have : Polynomial.aeval x q =
        ∑ i ∈ Finset.range n, algebraMap F (Ω F) (algebraMap K F (k i) - b i) * x ^ i := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, hsum, sub_zero, q, map_sum,
        Polynomial.aeval_C, Polynomial.aeval_X_pow, map_mul, ← IsScalarTower.algebraMap_apply]
    rw [this]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) (hF_lt _ ?_)
    · rw [map_pow]
      exact pow_le_one₀ zero_le hxv
    · have := P.maxSubmodule.neg_mem (hk i)
      rwa [neg_sub] at this
  -- factor `q` over `Ω`
  set qΩ := q.map (algebraMap K (Ω F))
  have hsplit := (IsAlgClosed.splits qΩ).eq_prod_roots
  have hroot : ∀ c ∈ qΩ.roots, c ∈ Kbar K F := by
    intro c hc
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hq0), Polynomial.IsRoot,
      Polynomial.eval_map_algebraMap] at hc
    exact mem_algebraicClosure_iff.mpr ⟨q, hq0, hc⟩
  have hlead : v (algebraMap K (Ω F) q.leadingCoeff) = 1 := by
    have hl0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    have h1 : v (algebraMap K (Ω F) q.leadingCoeff) ≤ 1 :=
      (W.valuation_le_one_iff _).mpr (algebraMap_mem_of_liesOver hW _)
    have h2 : v (algebraMap K (Ω F) q.leadingCoeff⁻¹) ≤ 1 :=
      (W.valuation_le_one_iff _).mpr (algebraMap_mem_of_liesOver hW _)
    rw [map_inv₀, map_inv₀] at h2
    have hpos : 0 < v (algebraMap K (Ω F) q.leadingCoeff) := by
      rw [zero_lt_iff, Ne, Valuation.zero_iff]
      exact (map_ne_zero _).mpr hl0
    exact le_antisymm h1 ((inv_le_one₀ hpos).mp h2)
  have hex : ∃ c ∈ qΩ.roots, v (x - c) < 1 := by
    by_contra hcon
    push Not at hcon
    have heq : Polynomial.aeval x q =
        algebraMap K (Ω F) q.leadingCoeff * (qΩ.roots.map fun c => x - c).prod := by
      rw [← Polynomial.aeval_map_algebraMap (Ω F)]
      change Polynomial.aeval x qΩ = _
      conv_lhs => rw [hsplit]
      simp [qΩ, Polynomial.leadingCoeff_map, Polynomial.eval_multiset_prod,
        Multiset.map_map]
    rw [heq, map_mul, hlead, one_mul, map_multiset_prod, Multiset.map_map] at hqx
    refine (lt_irrefl (1 : _)) (lt_of_eq_of_lt (Multiset.prod_eq_one ?_).symm hqx)
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hy
    have hcW : c ∈ W := coe_mem_of_liesOver hW ⟨c, hroot c hc⟩
    exact le_antisymm ((W.valuation_le_one_iff _).mpr (sub_mem hxW hcW)) (hcon c hc)
  obtain ⟨c, hc, hxc⟩ := hex
  refine ⟨⟨c, hroot c hc⟩, coe_mem_of_liesOver hW ⟨c, hroot c hc⟩, ?_⟩
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, W.valuation_lt_one_iff]
  exact hxc

/-- For `x ∈ Ω`, the map `σ ↦ σ x` on `Gal(Ω/F)` is locally constant. -/
theorem isLocallyConstant_apply (x : Ω F) :
    IsLocallyConstant fun σ : Gal(Ω F / F) => σ x := by
  refine IsLocallyConstant.iff_isOpen_fiber.mpr fun y => isOpen_iff_forall_mem_open.mpr ?_
  intro σ hσ
  refine ⟨(σ⁻¹ * ·) ⁻¹' MulAction.stabilizer Gal(Ω F / F) x, ?_,
    (stabilizer_isOpen_of_isIntegral x).preimage (continuous_const.mul continuous_id), ?_⟩
  · intro τ hτ
    have hτ' : (σ⁻¹ * τ) x = x := hτ
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hσ ⊢
    calc τ x = σ ((σ⁻¹ * τ) x) := by
          rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
      _ = y := by rw [hτ', hσ]
  · change σ⁻¹ * σ ∈ MulAction.stabilizer _ x
    rw [inv_mul_cancel]
    exact one_mem _

/-! ### Gauss norms for Krull valuations -/

section Gauss

open Polynomial

variable {R Γ : Type*} [Field R] [LinearOrderedCommGroupWithZero Γ]

/-- `γ` is the Gauss norm of `g` for the valuation `v`: the largest value of a coefficient. -/
def IsGaussNorm (v : Valuation R Γ) (g : R[X]) (γ : Γ) : Prop :=
  (∀ i, v (g.coeff i) ≤ γ) ∧ ∃ i, v (g.coeff i) = γ

/-- The Gauss norm is unique. -/
theorem IsGaussNorm.unique {v : Valuation R Γ} {g : R[X]} {γ₁ γ₂ : Γ}
    (h₁ : IsGaussNorm v g γ₁) (h₂ : IsGaussNorm v g γ₂) : γ₁ = γ₂ := by
  obtain ⟨i, hi⟩ := h₁.2
  obtain ⟨j, hj⟩ := h₂.2
  exact le_antisymm (hi ▸ h₂.1 i) (hj ▸ h₁.1 j)

/-- Gauss's lemma for a linear factor: `|g · (X - c)| = |g| · max(1, |c|)`. -/
theorem IsGaussNorm.mul_X_sub_C {v : Valuation R Γ} {g : R[X]} {γ : Γ}
    (h : IsGaussNorm v g γ) (c : R) : IsGaussNorm v (g * (X - C c)) (γ * max 1 (v c)) := by
  classical
  have hcoeff0 : (g * (X - C c)).coeff 0 = -(g.coeff 0 * c) := by simp [mul_coeff_zero]
  constructor
  · intro i
    cases i with
    | zero =>
      rw [hcoeff0, Valuation.map_neg, map_mul]
      exact mul_le_mul' (h.1 0) (le_max_right _ _)
    | succ a =>
      rw [coeff_mul_X_sub_C]
      refine (v.map_sub _ _).trans (max_le ?_ ?_)
      · exact (h.1 a).trans (le_mul_of_one_le_right' (le_max_left _ _))
      · rw [map_mul]
        exact mul_le_mul' (h.1 _) (le_max_right _ _)
  by_cases hγ : γ = 0
  · refine ⟨0, ?_⟩
    have : v (g.coeff 0) = 0 := le_antisymm (hγ ▸ h.1 0) zero_le
    rw [hγ, zero_mul, hcoeff0, Valuation.map_neg, map_mul, this, zero_mul]
  set S := g.support.filter fun i => v (g.coeff i) = γ
  have hmemS : ∀ i, v (g.coeff i) = γ → i ∈ S := fun i hi =>
    Finset.mem_filter.mpr ⟨mem_support_iff.mpr fun h0 => hγ (by rw [← hi, h0, map_zero]), hi⟩
  have hS : S.Nonempty := let ⟨i, hi⟩ := h.2; ⟨i, hmemS i hi⟩
  have hlt : ∀ i, i ∉ S → v (g.coeff i) < γ := fun i hi =>
    lt_of_le_of_ne (h.1 i) fun h' => hi (hmemS i h')
  have hS' : ∀ i ∈ S, v (g.coeff i) = γ := fun i hi => (Finset.mem_filter.mp hi).2
  rcases le_or_gt (v c) 1 with hc | hc
  · rw [max_eq_left hc, mul_one]
    have hi := hS' _ (S.max'_mem hS)
    refine ⟨S.max' hS + 1, ?_⟩
    have hnot : S.max' hS + 1 ∉ S := fun h' => by
      have := S.le_max' _ h'
      omega
    rw [coeff_mul_X_sub_C, v.map_sub_eq_of_lt_left, hi]
    rw [hi, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hc) (hlt _ hnot)
  · rw [max_eq_right hc.le]
    have hi := hS' _ (S.min'_mem hS)
    by_cases hi0 : S.min' hS = 0
    · refine ⟨0, ?_⟩
      rw [hcoeff0, Valuation.map_neg, map_mul, ← hi0, hi]
    · obtain ⟨a, ha⟩ : ∃ a, S.min' hS = a + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hi0).symm⟩
      refine ⟨a + 1, ?_⟩
      have hnot : a ∉ S := fun h' => by
        have := S.min'_le _ h'
        omega
      rw [coeff_mul_X_sub_C, v.map_sub_eq_of_lt_right, map_mul, ← ha, hi]
      rw [map_mul, ← ha, hi]
      calc v (g.coeff a) < γ := hlt a hnot
        _ = γ * 1 := (mul_one γ).symm
        _ < γ * v c := mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr hγ)

/-- Gauss's lemma for a split polynomial: `|a ∏ (X - r)| = |a| ∏ max(1, |r|)`. -/
theorem isGaussNorm_C_mul_prod (v : Valuation R Γ) (a : R) (M : Multiset R) :
    IsGaussNorm v (C a * (M.map fun r => X - C r).prod)
      (v a * (M.map fun r => max 1 (v r)).prod) := by
  induction M using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
    refine ⟨fun i => ?_, 0, by simp⟩
    rw [coeff_C]
    split_ifs <;> simp
  | cons r M ih =>
    have := ih.mul_X_sub_C r
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have e1 : C a * ((X - C r) * (M.map fun r => X - C r).prod) =
        C a * (M.map fun r => X - C r).prod * (X - C r) := by ring
    have e2 : v a * (max 1 (v r) * (M.map fun r => max 1 (v r)).prod) =
        v a * (M.map fun r => max 1 (v r)).prod * max 1 (v r) := by ac_rfl
    rw [e1, e2]
    exact this

end Gauss

/-! ### Surjectivity of the decomposition group onto `G_K` -/

namespace Place

/-- The valuation subrings of `Ω` containing `O_P`. -/
def Below (P : Place K F) (V : ValuationSubring (Ω F)) : Prop :=
  ∀ a ∈ P.valuationSubring, algebraMap F (Ω F) a ∈ V

/-- The elements of `Ω` lying in every valuation subring that contains `O_P`. (This is the
integral closure of `O_P` in `Ω`, but we do not need this.) -/
def omegaIntegers (P : Place K F) : Subring (Ω F) where
  carrier := {b | ∀ V : ValuationSubring (Ω F), P.Below V → b ∈ V}
  mul_mem' ha hb V hV := mul_mem (ha V hV) (hb V hV)
  one_mem' V _ := V.one_mem
  add_mem' ha hb V hV := add_mem (ha V hV) (hb V hV)
  zero_mem' V _ := V.zero_mem
  neg_mem' ha V hV := neg_mem (ha V hV)

end Place

/-- A place of `Ω` over `P` contains `O_P`. -/
theorem LiesOver.below {P : Place K F} {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P) :
    P.Below W :=
  fun a ha => (hW a).mpr ha

/-- The constants `K̄` lie in every valuation subring of `Ω` containing `O_P`. -/
theorem coe_mem_of_below {P : Place K F} {V : ValuationSubring (Ω F)} (hV : P.Below V)
    (c : Kbar K F) : (c : Ω F) ∈ V := by
  have hK : ∀ a : K, algebraMap K (Ω F) a ∈ V := fun a => by
    rw [IsScalarTower.algebraMap_apply K F (Ω F)]
    exact hV _ (.inr (P.ord_algebraMap a).ge)
  have hc : IsIntegral K (c : Ω F) := (mem_algebraicClosure_iff.mp c.2).isIntegral
  let φ : K →+* V.toSubring := (algebraMap K (Ω F)).codRestrict V.toSubring hK
  have := IsIntegral.map_of_comp_eq φ (RingHom.id (Ω F)) (RingHom.ext fun _ => rfl) hc
  exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring this

/-- For `x ∈ W` there is `s` with `v_W(s) = 1` such that `s` and `s x` lie in every valuation
subring of `Ω` containing `O_P`. Hence `W` is the localization of `omegaIntegers` at its center.
The proof uses Gauss's lemma for the normalized minimal polynomial of `x`: `s` is its leading
coefficient times the product of the roots `r` with `v_W(r) > 1`. -/
theorem exists_denominator {P : Place K F} {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P)
    {x : Ω F} (hx : x ∈ W) :
    ∃ s : Ω F, W.valuation s = 1 ∧ ∀ V : ValuationSubring (Ω F), P.Below V → s ∈ V ∧ s * x ∈ V := by
  classical
  set v := W.valuation
  have hxv : v x ≤ 1 := (W.valuation_le_one_iff x).mpr hx
  set p := minpoly F x
  have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  obtain ⟨j, hj, hjmax⟩ := p.support.exists_max_image
    (fun i => v (algebraMap F (Ω F) (p.coeff i))) (Polynomial.nonempty_support_iff.mpr hp0)
  have haj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hb : ∀ i, p.coeff i / p.coeff j ∈ P.valuationSubring := by
    intro i
    rw [← valuation_le_one_iff_of_liesOver hW, map_div₀, map_div₀]
    by_cases hi : i ∈ p.support
    · exact div_le_one_of_le₀ (hjmax i hi) zero_le
    · rw [Polynomial.notMem_support_iff.mp hi]
      simp
  set g : Polynomial (Ω F) := (Polynomial.C (p.coeff j)⁻¹ * p).map (algebraMap F (Ω F))
  have hgcoeff : ∀ i, g.coeff i = algebraMap F (Ω F) (p.coeff i / p.coeff j) := fun i => by
    simp [g, Polynomial.coeff_map, Polynomial.coeff_C_mul, div_eq_inv_mul]
  have hg0 : g ≠ 0 := fun h => by
    have := hgcoeff j
    rw [h, Polynomial.coeff_zero, div_self haj, map_one] at this
    exact zero_ne_one this
  have hroot : x ∈ g.roots := by
    rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    simp [p]
  set M := g.roots
  set a := g.leadingCoeff
  have hsplit := (IsAlgClosed.splits g).eq_prod_roots
  have hgauss : ∀ V : ValuationSubring (Ω F), P.Below V →
      V.valuation a * (M.map fun r => max 1 (V.valuation r)).prod = 1 := by
    intro V hV
    have h1 : IsGaussNorm V.valuation g 1 :=
      ⟨fun i => by rw [hgcoeff, V.valuation_le_one_iff]; exact hV _ (hb i),
        j, by rw [hgcoeff, div_self haj, map_one, map_one]⟩
    have h2 := isGaussNorm_C_mul_prod V.valuation a M
    rw [← hsplit] at h2
    exact h2.unique h1
  have hbound : ∀ V : ValuationSubring (Ω F), P.Below V → ∀ N R : Multiset (Ω F), N + R = M →
      V.valuation a * (N.map V.valuation).prod ≤ 1 := by
    intro V hV N R hNR
    rw [← hgauss V hV, ← hNR, Multiset.map_add, Multiset.prod_add, ← mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_right' (Multiset.one_le_prod_of_one_le ?_))
    · exact mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ fun r _ => le_max_right _ _)
    · intro y hy
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy
      exact le_max_left _ _
  set T := M.filter fun r => 1 < v r
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem (s := M.filter fun r => ¬ 1 < v r)
    (Multiset.mem_filter.mpr ⟨hroot, not_lt.mpr hxv⟩)
  refine ⟨a * T.prod, ?_, fun V hV => ⟨?_, ?_⟩⟩
  · have h := hgauss W hW.below
    rw [← Multiset.filter_add_not (fun r => 1 < v r) M, Multiset.map_add,
      Multiset.prod_add] at h
    have hT : (T.map fun r => max 1 (v r)) = T.map v :=
      Multiset.map_congr rfl fun r hr => max_eq_right (Multiset.mem_filter.mp hr).2.le
    have hT' : ((M.filter fun r => ¬ 1 < v r).map fun r => max 1 (v r)).prod = 1 :=
      Multiset.prod_eq_one fun y hy => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
        exact max_eq_left (not_lt.mp (Multiset.mem_filter.mp hr).2)
    rw [hT, hT', mul_one] at h
    rw [map_mul, map_multiset_prod]
    exact h
  · rw [← V.valuation_le_one_iff, map_mul, map_multiset_prod]
    exact hbound V hV T _ (Multiset.filter_add_not _ M)
  · rw [← V.valuation_le_one_iff, map_mul, map_mul, map_multiset_prod, mul_assoc,
      mul_comm _ (V.valuation x), ← Multiset.prod_cons, ← Multiset.map_cons]
    refine hbound V hV (x ::ₘ T) R ?_
    rw [Multiset.cons_add, ← Multiset.add_cons, ← hR, Multiset.filter_add_not]

/-- `Gal(Ω/F)` preserves `omegaIntegers`. -/
theorem smul_mem_omegaIntegers {P : Place K F} (σ : Gal(Ω F / F)) {b : Ω F}
    (hb : b ∈ P.omegaIntegers) : σ b ∈ P.omegaIntegers := by
  intro V hV
  have hV' : P.Below (σ⁻¹ • V) := fun a ha => by
    rw [mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def, AlgEquiv.commutes]
    exact hV a ha
  have := hb _ hV'
  rwa [mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def] at this

/-- `Gal(Ω/F)` acts on `omegaIntegers`. -/
instance (P : Place K F) : MulSemiringAction Gal(Ω F / F) P.omegaIntegers where
  smul σ b := ⟨σ b, smul_mem_omegaIntegers σ b.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero σ := Subtype.ext (map_zero σ)
  smul_add σ _ _ := Subtype.ext (map_add σ _ _)
  smul_one σ := Subtype.ext (map_one σ)
  smul_mul σ _ _ := Subtype.ext (map_mul σ _ _)

/-- The action on `omegaIntegers` is the action on `Ω`. -/
theorem coe_smul_omegaIntegers {P : Place K F} (σ : Gal(Ω F / F)) (b : P.omegaIntegers) :
    ((σ • b : P.omegaIntegers) : Ω F) = σ b :=
  rfl

/-- `omegaIntegers` is an `O_P`-algebra. -/
instance (P : Place K F) : Algebra P.valuationSubring P.omegaIntegers :=
  RingHom.toAlgebra <| ((algebraMap F (Ω F)).comp P.valuationSubring.subtype).codRestrict
    P.omegaIntegers fun a _ hV => hV a a.2

/-- `O_P → omegaIntegers` is the inclusion `F → Ω`. -/
theorem coe_algebraMap_omegaIntegers {P : Place K F} (a : P.valuationSubring) :
    ((algebraMap P.valuationSubring P.omegaIntegers a : P.omegaIntegers) : Ω F) =
      algebraMap F (Ω F) a :=
  rfl

/-- The Galois action is `O_P`-linear. -/
instance (P : Place K F) :
    SMulCommClass Gal(Ω F / F) P.valuationSubring P.omegaIntegers where
  smul_comm σ a b := Subtype.ext <| by
    change σ (algebraMap F (Ω F) a * b) = algebraMap F (Ω F) a * σ b
    rw [map_mul, AlgEquiv.commutes]

/-- For a place `W` of `Ω` over a rational place `P` of `F/K`, the decomposition group of `W`
maps onto `G_K` by restriction to the constants (Bourbaki, *Commutative Algebra*, Ch. V, §2,
no. 3, Prop. 6; Neukirch, *Algebraic Number Theory*, Ch. I, Prop. 9.4 for finite extensions).

Let `B = omegaIntegers P` and `𝔔 = m_W ∩ B`. The stabilizer of `𝔔` in `Gal(Ω/F)` maps onto
`Aut((B/𝔔)/(O_P/𝔔 ∩ O_P))` (`Ideal.Quotient.stabilizerHom_surjective_of_profinite`). Since
`P` is rational and the residue field of `W` is the image of `K̄`, `B/𝔔 = K̄` and every
`g ∈ G_K` gives such an automorphism; a lift `τ` acts on `K̄` as `g`. Finally `τ` stabilizes
`W`, because `W` is the localization of `B` at `𝔔` (`exists_denominator`). -/
theorem exists_mem_decompositionSubgroup_res_eq_of_charZero [CharZero K] {P : Place K F}
    (hP : P.IsRational) {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P) (g : GK K F) :
    ∃ σ ∈ decompositionSubgroup F W, res K F σ = g := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set B := P.omegaIntegers
  set A := P.valuationSubring
  have hBW : B ≤ W.toSubring := fun b hb => hb W hW.below
  let Q : Ideal B := (IsLocalRing.maximalIdeal W).comap (Subring.inclusion hBW)
  have hQ : ∀ b : B, b ∈ Q ↔ W.valuation (b : Ω F) < 1 := fun b =>
    W.valuation_lt_one_iff (Subring.inclusion hBW b)
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω F / F) B := ⟨continuous_prod_of_discrete_right.mpr fun b =>
    (IsLocallyConstant.desc (fun σ : Gal(Ω F / F) => σ • b) Subtype.val
      (isLocallyConstant_apply (b : Ω F)) Subtype.val_injective).continuous⟩
  have : Algebra.IsInvariant A B Gal(Ω F / F) := ⟨fun b hb => by
    have hfix : (b : Ω F) ∈ (⊥ : IntermediateField F (Ω F)) :=
      (InfiniteGalois.mem_bot_iff_fixed _).mpr fun σ => congrArg Subtype.val (hb σ)
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hfix
    have hyA : y ∈ A := (hW y).mp (hy ▸ b.2 W hW.below)
    exact ⟨⟨y, hyA⟩, Subtype.ext hy⟩⟩
  -- the residue ring `B/Q` is `K̄`
  let ι : Kbar K F →+* B :=
    (Kbar K F).val.toRingHom.codRestrict B fun c _ hV => coe_mem_of_below hV c
  let e0 : Kbar K F →+* B ⧸ Q := (Ideal.Quotient.mk Q).comp ι
  have he0inj : Function.Injective e0 := e0.injective
  have he0surj : Function.Surjective e0 := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c, hc, hbc⟩ := exists_residue_eq_of_liesOver hP hW ⟨b, hBW b.2⟩
    refine ⟨c, (Ideal.Quotient.eq.mpr ((hQ _).mpr ?_)).symm⟩
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, W.valuation_lt_one_iff] at hbc
    exact hbc
  let e : Kbar K F ≃+* B ⧸ Q := RingEquiv.ofBijective e0 ⟨he0inj, he0surj⟩
  let gr : (B ⧸ Q) ≃+* (B ⧸ Q) := e.symm.trans (g.toRingEquiv.trans e)
  have hgr : ∀ c, gr (e c) = e (g c) := fun c => by simp [gr]
  have hcomm : ∀ x : A ⧸ Q.under A, gr (algebraMap _ _ x) = algebraMap _ _ x := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver]
    obtain ⟨k, hk⟩ := exists_sub_mem_maxSubmodule hP a.2
    have hak : Ideal.Quotient.mk Q (algebraMap A B a) = e (algebraMap K (Kbar K F) k) := by
      refine Ideal.Quotient.eq.mpr ((hQ _).mpr ?_)
      have heq : ((algebraMap A B a - ι (algebraMap K (Kbar K F) k) : B) : Ω F) =
          algebraMap F (Ω F) ((a : F) - algebraMap K F k) := by
        rw [map_sub, ← IsScalarTower.algebraMap_apply]
        rfl
      rw [heq]
      exact valuation_lt_one_of_mem_maxSubmodule hW hk
    rw [hak, hgr, AlgEquiv.commutes]
  let gq : (B ⧸ Q) ≃ₐ[A ⧸ Q.under A] (B ⧸ Q) := AlgEquiv.ofRingEquiv (f := gr) hcomm
  obtain ⟨τ, hτ⟩ :=
    Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(Ω F / F)) (Q.under A) Q gq
  refine ⟨τ.1, ?_, ?_⟩
  · -- an element stabilizing `Q` stabilizes `W`
    have key : ∀ ρ ∈ MulAction.stabilizer Gal(Ω F / F) Q, ∀ y ∈ W, ρ y ∈ W := by
      intro ρ hρ y hy
      obtain ⟨s, hs1, hs⟩ := exists_denominator hW hy
      have hsB : s ∈ B := fun V hV => (hs V hV).1
      have hsyB : s * y ∈ B := fun V hV => (hs V hV).2
      have hρs : W.valuation (ρ s) = 1 := by
        refine le_antisymm ((W.valuation_le_one_iff _).mpr
          (smul_mem_omegaIntegers ρ hsB W hW.below)) (not_lt.mp fun hlt => ?_)
        have h1 : ρ • (⟨s, hsB⟩ : B) ∈ Q := (hQ _).mpr hlt
        rw [← MulAction.mem_stabilizer_iff.mp hρ, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
          inv_smul_smul] at h1
        exact (ne_of_lt ((hQ _).mp h1)) hs1
      have h2 : W.valuation (ρ (s * y)) ≤ 1 :=
        (W.valuation_le_one_iff _).mpr (smul_mem_omegaIntegers ρ hsyB W hW.below)
      rw [map_mul, map_mul, hρs, one_mul] at h2
      exact (W.valuation_le_one_iff _).mp h2
    refine MulAction.mem_stabilizer_iff.mpr ?_
    ext y
    rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
    constructor
    · intro hy
      have := key τ.1 τ.2 _ hy
      rwa [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
    · exact key τ.1⁻¹ (inv_mem τ.2) y
  · -- `τ` acts on `K̄` as `g`
    refine AlgEquiv.ext fun c => he0inj ?_
    have h1 : e0 (res K F τ.1 c) = Ideal.Quotient.mk Q (τ • ι c) := by
      change Ideal.Quotient.mk Q (ι (res K F τ.1 c)) = _
      congr 1
      exact Subtype.ext (res_apply_coe K F τ.1 c)
    have h2 := Ideal.Quotient.stabilizerHom_apply Q (Q.under A) Gal(Ω F / F) τ (ι c)
    rw [hτ] at h2
    rw [h1, ← h2]
    exact hgr c

/-- Over a number field the decomposition group of a rational place surjects onto `G_K`. -/
theorem exists_mem_decompositionSubgroup_res_eq [NumberField K] {P : Place K F}
    (hP : P.IsRational) {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P) (g : GK K F) :
    ∃ σ ∈ decompositionSubgroup F W, res K F σ = g :=
  exists_mem_decompositionSubgroup_res_eq_of_charZero hP hW g

end SectionConjecture
