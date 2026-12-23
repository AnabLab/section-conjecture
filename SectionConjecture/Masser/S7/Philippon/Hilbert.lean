import SectionConjecture.Masser.S6.Bezout
import SectionConjecture.Masser.S7.Philippon.Translate

/-!
# S7b. Elementary properties of Hilbert functions

For subsets of `ℙ^σ(ℂ)` (with `PS.hilbertFn`, `PS.dim`, `PS.deg` of S6a):

* `hilbertFn_le_of_ker_le`: a linear map out of the forms of degree `ν` whose kernel lies
  in `vanishing S ν` bounds `hilbertFn S ν` by the dimension of its target;
* monotonicity, subadditivity over unions, the bound `(ν + 1) ^ card σ`;
* `exists_bound`: the Hilbert function is `O((ν + 1) ^ dim S)`; `S6b.dim_mono`,
  `dim_biUnion_le`;
* `hilbertFn_le_of_pull`, `dim_le_of_pull`, `deg_le_of_pull`: comparison under a family of
  polynomial substitutions of degree `a` (used for translates);
* `deg_biUnion_le`: the degree of a finite union is at most the sum of the degrees of its
  pieces of maximal dimension.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial Filter

namespace SectionConjecture.Masser

noncomputable section

namespace S7b

open PS

variable {σ : Type} [Fintype σ]

omit [Fintype σ] in
omit [Fintype σ] in
/-! ## Linear algebra -/

theorem hilbertFn_le_of_ker_le {S : Set (PS σ)} {ν : ℕ} {N : Type*} [AddCommGroup N]
    [Module ℂ N] [Module.Finite ℂ N] (f : homogeneousSubmodule σ ℂ ν →ₗ[ℂ] N)
    (h : LinearMap.ker f ≤ vanishing S ν) : hilbertFn S ν ≤ Module.finrank ℂ N := by
  have h1 : hilbertFn S ν ≤
      Module.finrank ℂ (homogeneousSubmodule σ ℂ ν ⧸ LinearMap.ker f) :=
    LinearMap.finrank_le_finrank_of_surjective (f := Submodule.factor h)
      (Submodule.factor_surjective h)
  rw [f.quotKerEquivRange.finrank_eq] at h1
  exact h1.trans (Submodule.finrank_le _)

theorem finsuppAntidiag_card_le [DecidableEq σ] (ν : ℕ) :
    (Finset.univ.finsuppAntidiag ν : Finset (σ →₀ ℕ)).card ≤ (ν + 1) ^ Fintype.card σ := by
  have : (Finset.univ.finsuppAntidiag ν : Finset (σ →₀ ℕ)).card ≤
      (Fintype.piFinset fun _ : σ => Finset.range (ν + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun d => ⇑d) (fun d hd => ?_)
      (fun d _ e _ h => DFunLike.coe_injective h)
    rw [Finset.mem_coe] at hd
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have := (Finset.mem_finsuppAntidiag.mp hd).1
    exact Nat.lt_succ_of_le
      (this ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  rwa [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at this

theorem finrank_homogeneousSubmodule_le (ν : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule σ ℂ ν) ≤ (ν + 1) ^ Fintype.card σ := by
  classical
  set s : Finset (σ →₀ ℕ) := Finset.univ.finsuppAntidiag ν
  set t : Finset (MvPolynomial σ ℂ) := s.image fun d => monomial d (1 : ℂ)
  have hle : homogeneousSubmodule σ ℂ ν ≤ Submodule.span ℂ (t : Set (MvPolynomial σ ℂ)) := by
    intro p hp
    rw [mem_homogeneousSubmodule] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have : monomial d (p.coeff d) = p.coeff d • monomial d (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [t, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨d, ?_, rfl⟩
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    have h1 := hp (mem_support_iff.mp hd)
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  calc Module.finrank ℂ (homogeneousSubmodule σ ℂ ν)
      ≤ Module.finrank ℂ (Submodule.span ℂ (t : Set (MvPolynomial σ ℂ))) :=
        LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion hle)
          (Submodule.inclusion_injective hle)
    _ ≤ t.card := finrank_span_finset_le_card t
    _ ≤ s.card := Finset.card_image_le
    _ ≤ (ν + 1) ^ Fintype.card σ := finsuppAntidiag_card_le ν

/-! ## Basic bounds -/

theorem hilbertFn_le_pow (S : Set (PS σ)) (ν : ℕ) :
    hilbertFn S ν ≤ (ν + 1) ^ Fintype.card σ :=
  (Submodule.finrank_quotient_le _).trans (finrank_homogeneousSubmodule_le ν)

theorem hilbertFn_biUnion_le {ι : Type*} (s : Finset ι) (A : ι → Set (PS σ)) (ν : ℕ) :
    hilbertFn (⋃ i ∈ s, A i) ν ≤ ∑ i ∈ s, hilbertFn (A i) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S6b.hilbertFn_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (S6b.hilbertFn_union_le _ _ ν).trans (Nat.add_le_add_left ih _)

/-! ## Dimension -/

theorem exists_bound (S : Set (PS σ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℕ, (hilbertFn S ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ dim S := by
  have hne : {d : ℕ | ∃ C : ℝ, ∀ ν : ℕ, (hilbertFn S ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ d}.Nonempty :=
    ⟨Fintype.card σ, 1, fun ν => by
      rw [one_mul]
      exact_mod_cast hilbertFn_le_pow S ν⟩
  obtain ⟨C, hC⟩ := Nat.sInf_mem hne
  refine ⟨C, ?_, hC⟩
  have := hC 0
  simp only [CharP.cast_eq_zero, zero_add, one_pow, mul_one] at this
  exact (Nat.cast_nonneg _).trans this

omit [Fintype σ] in
theorem dim_le_of_bound {S : Set (PS σ)} {d : ℕ} {C : ℝ}
    (h : ∀ ν : ℕ, (hilbertFn S ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ d) : dim S ≤ d :=
  Nat.sInf_le ⟨C, h⟩

theorem exists_bound_of_le {S : Set (PS σ)} {e : ℕ} (he : dim S ≤ e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℕ, (hilbertFn S ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ e := by
  obtain ⟨C, hC0, hC⟩ := exists_bound S
  refine ⟨C, hC0, fun ν => (hC ν).trans ?_⟩
  gcongr
  · linarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]

theorem dim_empty_le (e : ℕ) : dim (∅ : Set (PS σ)) ≤ e :=
  dim_le_of_bound (C := 0) fun ν => by simp [S6b.hilbertFn_empty]

theorem dim_union_le {S T : Set (PS σ)} {e : ℕ} (hS : dim S ≤ e) (hT : dim T ≤ e) :
    dim (S ∪ T) ≤ e := by
  obtain ⟨C, -, hC⟩ := exists_bound_of_le hS
  obtain ⟨C', -, hC'⟩ := exists_bound_of_le hT
  refine dim_le_of_bound (C := C + C') fun ν => ?_
  calc (hilbertFn (S ∪ T) ν : ℝ) ≤ hilbertFn S ν + hilbertFn T ν := by
        exact_mod_cast S6b.hilbertFn_union_le S T ν
    _ ≤ C * ((ν : ℝ) + 1) ^ e + C' * ((ν : ℝ) + 1) ^ e := add_le_add (hC ν) (hC' ν)
    _ = (C + C') * ((ν : ℝ) + 1) ^ e := by ring

theorem dim_biUnion_le {ι : Type*} (s : Finset ι) (A : ι → Set (PS σ)) {e : ℕ}
    (h : ∀ i ∈ s, dim (A i) ≤ e) : dim (⋃ i ∈ s, A i) ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dim_empty_le e
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact dim_union_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## Comparison under substitutions -/

theorem hilbertFn_le_of_pull {A B : Set (PS σ)} {J : Type} [Fintype J] {a : ℕ}
    (φ : J → MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (hφ : ∀ j (q : MvPolynomial σ ℂ) (d : ℕ), q.IsHomogeneous d →
      (φ j q).IsHomogeneous (a * d))
    (h : ∀ (q : MvPolynomial σ ℂ) (d : ℕ), q.IsHomogeneous d →
      (∀ j, ∀ x ∈ A, eval x.rep (φ j q) = 0) → ∀ y ∈ B, eval y.rep q = 0) (ν : ℕ) :
    hilbertFn B ν ≤ Fintype.card J * hilbertFn A (a * ν) := by
  let f : homogeneousSubmodule σ ℂ ν →ₗ[ℂ]
      (J → homogeneousSubmodule σ ℂ (a * ν) ⧸ vanishing A (a * ν)) :=
    LinearMap.pi fun j => (vanishing A (a * ν)).mkQ ∘ₗ
      ((φ j).toLinearMap.restrict (p := homogeneousSubmodule σ ℂ ν)
        (q := homogeneousSubmodule σ ℂ (a * ν))
        fun q hq => (mem_homogeneousSubmodule _ _).mpr
          (hφ j q ν ((mem_homogeneousSubmodule _ _).mp hq)))
  have hker : LinearMap.ker f ≤ vanishing B ν := by
    intro p hp
    rw [LinearMap.mem_ker] at hp
    rw [PS.mem_vanishing]
    refine h p ν ((mem_homogeneousSubmodule _ _).mp p.2) fun j x hx => ?_
    have := congrFun hp j
    simp only [f, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at this
    exact PS.mem_vanishing.mp this x hx
  have := hilbertFn_le_of_ker_le f hker
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this

theorem dim_le_of_le_comp {A B : Set (PS σ)} {K : ℕ} {a : ℕ} (ha : 1 ≤ a)
    (hle : ∀ ν, hilbertFn B ν ≤ K * hilbertFn A (a * ν)) : dim B ≤ dim A := by
  obtain ⟨C, hC0, hC⟩ := exists_bound A
  refine dim_le_of_bound (C := K * C * (a : ℝ) ^ dim A) fun ν => ?_
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  calc (hilbertFn B ν : ℝ) ≤ K * hilbertFn A (a * ν) := by exact_mod_cast hle ν
    _ ≤ K * (C * (((a * ν : ℕ) : ℝ) + 1) ^ dim A) := by gcongr; exact hC _
    _ ≤ K * (C * ((a : ℝ) * ((ν : ℝ) + 1)) ^ dim A) := by
        gcongr
        push_cast
        nlinarith
    _ = K * C * (a : ℝ) ^ dim A * ((ν : ℝ) + 1) ^ dim A := by rw [mul_pow]; ring

/-! ## Degree -/

/-- The normalised Hilbert function `e! · h(S, ν) / ν ^ e`. -/
def degSeq (S : Set (PS σ)) (e ν : ℕ) : ℝ :=
  (e.factorial : ℝ) * hilbertFn S ν / (ν : ℝ) ^ e

omit [Fintype σ] in
theorem deg_eq_limsup (S : Set (PS σ)) : deg S = limsup (degSeq S (dim S)) atTop := rfl

omit [Fintype σ] in
theorem degSeq_nonneg (S : Set (PS σ)) (e ν : ℕ) : 0 ≤ degSeq S e ν := by
  unfold degSeq
  positivity

theorem exists_degSeq_le {S : Set (PS σ)} {e : ℕ} (he : dim S ≤ e) :
    ∃ M : ℝ, ∀ ν : ℕ, 1 ≤ ν → degSeq S e ν ≤ M := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_le he
  refine ⟨e.factorial * C * 2 ^ e, fun ν hν => ?_⟩
  have hν' : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hpos : (0 : ℝ) < (ν : ℝ) ^ e := by positivity
  rw [degSeq, div_le_iff₀ hpos]
  calc (e.factorial : ℝ) * hilbertFn S ν ≤ e.factorial * (C * ((ν : ℝ) + 1) ^ e) := by
        gcongr
        exact hC ν
    _ ≤ e.factorial * (C * (2 * (ν : ℝ)) ^ e) := by
        gcongr
        linarith
    _ = e.factorial * C * 2 ^ e * (ν : ℝ) ^ e := by ring

theorem isBoundedUnder_degSeq {S : Set (PS σ)} {e : ℕ} (he : dim S ≤ e) :
    IsBoundedUnder (· ≤ ·) atTop (degSeq S e) := by
  obtain ⟨M, hM⟩ := exists_degSeq_le he
  exact isBoundedUnder_of_eventually_le (a := M) (eventually_atTop.mpr ⟨1, hM⟩)

omit [Fintype σ] in
theorem isCoboundedUnder_degSeq (S : Set (PS σ)) (e : ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop (degSeq S e) :=
  isCoboundedUnder_le_of_eventually_le atTop (x := 0)
    (Eventually.of_forall fun ν => degSeq_nonneg S e ν)

theorem eventually_degSeq_lt (S : Set (PS σ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ν in atTop, degSeq S (dim S) ν < deg S + ε :=
  eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) (isBoundedUnder_degSeq le_rfl)

theorem eventually_degSeq_lt_of_dim_lt {S : Set (PS σ)} {e : ℕ} (he : dim S < e) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ ν in atTop, degSeq S e ν < ε := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_le (Nat.le_pred_of_lt he)
  set M : ℝ := e.factorial * C * 2 ^ (e - 1)
  have hM : 0 ≤ M := by positivity
  filter_upwards [eventually_gt_atTop ⌈M / ε⌉₊, eventually_ge_atTop 1] with ν hν hν1
  have hν' : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hνpos : (0 : ℝ) < ν := by linarith
  have hlt : M / ε < ν := (Nat.lt_of_ceil_lt hν)
  have hMν : M / ν < ε := by
    rw [div_lt_iff₀ hνpos]
    rw [div_lt_iff₀ hε] at hlt
    linarith
  refine lt_of_le_of_lt ?_ hMν
  have he1 : e = (e - 1) + 1 := by omega
  rw [degSeq, div_le_div_iff₀ (by positivity) hνpos]
  calc (e.factorial : ℝ) * hilbertFn S ν * ν
      ≤ e.factorial * (C * ((ν : ℝ) + 1) ^ (e - 1)) * ν := by
        gcongr
        exact hC ν
    _ ≤ e.factorial * (C * (2 * (ν : ℝ)) ^ (e - 1)) * ν := by
        gcongr
        linarith
    _ = M * (ν : ℝ) ^ ((e - 1) + 1) := by rw [pow_succ]; ring
    _ = M * (ν : ℝ) ^ e := by rw [← he1]

/-- **Degree under substitutions.** If `h(B, ν) ≤ K h(A, a ν)` and `dim B = dim A`, then
`deg B ≤ K a ^ dim A deg A`. -/
theorem deg_le_of_le_comp {A B : Set (PS σ)} {K : ℝ} {a : ℕ} (hK : 0 ≤ K) (ha : 1 ≤ a)
    (hle : ∀ ν, (hilbertFn B ν : ℝ) ≤ K * hilbertFn A (a * ν)) (hdim : dim B = dim A) :
    deg B ≤ K * (a : ℝ) ^ dim A * deg A := by
  set e := dim A
  set L := K * (a : ℝ) ^ e
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hL : 0 ≤ L := by positivity
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (L + 1)
  have hε : 0 < ε := by positivity
  have htend : Tendsto (fun ν : ℕ => a * ν) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n ha) tendsto_id
  have h1 : ∀ᶠ ν in atTop, degSeq A e (a * ν) < deg A + ε :=
    htend.eventually (eventually_degSeq_lt A hε)
  have h2 : ∀ᶠ ν in atTop, degSeq B e ν ≤ L * (deg A + ε) := by
    filter_upwards [h1, eventually_ge_atTop 1] with ν hν hν1
    have hνpos : (0 : ℝ) < ν := by exact_mod_cast hν1
    calc degSeq B e ν = (e.factorial : ℝ) * hilbertFn B ν / (ν : ℝ) ^ e := rfl
      _ ≤ (e.factorial : ℝ) * (K * hilbertFn A (a * ν)) / (ν : ℝ) ^ e := by
          gcongr
          exact hle ν
      _ = L * degSeq A e (a * ν) := by
          rw [degSeq, Nat.cast_mul, mul_pow]
          field_simp
          simp only [L]
          ring
      _ ≤ L * (deg A + ε) := by gcongr
  have h3 : deg B ≤ L * (deg A + ε) := by
    rw [deg_eq_limsup, hdim]
    exact limsup_le_of_le (isCoboundedUnder_degSeq B e) h2
  have h4 : L * ε ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith [mul_add L (deg A) ε]

/-- **Degree of a finite union.** The degree of `⋃ Y i` is at most the sum of the degrees
of the pieces of maximal dimension. -/
theorem deg_biUnion_le {ι : Type*} (s : Finset ι) (Y : ι → Set (PS σ)) :
    deg (⋃ i ∈ s, Y i) ≤
      ∑ i ∈ s with dim (Y i) = dim (⋃ i ∈ s, Y i), deg (Y i) := by
  classical
  set A := ⋃ i ∈ s, Y i
  set e := dim A
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (s.card + 1)
  have hε : 0 < ε := by positivity
  have hev : ∀ᶠ ν in atTop, ∀ i ∈ s,
      degSeq (Y i) e ν < (if dim (Y i) = e then deg (Y i) else 0) + ε := by
    rw [eventually_all_finset]
    intro i hi
    have hsub : Y i ⊆ A := fun x hx => Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩
    by_cases hdi : dim (Y i) = e
    · simp only [hdi, ↓reduceIte]
      have := eventually_degSeq_lt (Y i) hε
      rwa [hdi] at this
    · simp only [hdi, ↓reduceIte, zero_add]
      exact eventually_degSeq_lt_of_dim_lt (lt_of_le_of_ne (S6b.dim_mono hsub) hdi) hε
  have h2 : ∀ᶠ ν in atTop, degSeq A e ν ≤
      ∑ i ∈ s, ((if dim (Y i) = e then deg (Y i) else 0) + ε) := by
    filter_upwards [hev] with ν hν
    calc degSeq A e ν ≤ ∑ i ∈ s, degSeq (Y i) e ν := by
          unfold degSeq
          rw [← Finset.sum_div, ← Finset.mul_sum]
          gcongr
          exact_mod_cast hilbertFn_biUnion_le s Y ν
      _ ≤ _ := Finset.sum_le_sum fun i hi => (hν i hi).le
  have h3 := limsup_le_of_le (isCoboundedUnder_degSeq A e) h2
  rw [← deg_eq_limsup, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul] at h3
  have h4 : (s.card : ℝ) * ε ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ## Separating points; sets of dimension `0` -/

omit [Fintype σ] in
/-- Two distinct points have a nonvanishing `2 × 2` minor. -/
theorem exists_minor_ne_zero {x y : PS σ} (hxy : x ≠ y) :
    ∃ i j, x.rep i * y.rep j - x.rep j * y.rep i ≠ 0 := by
  by_contra! h
  obtain ⟨j, hj⟩ : ∃ j, y.rep j ≠ 0 := by
    by_contra! h'
    exact PS.rep_ne_zero y (funext h')
  set c := x.rep j / y.rep j
  have hx : x.rep = c • y.rep := by
    funext i
    have := h i j
    simp only [Pi.smul_apply, smul_eq_mul, c]
    field_simp
    linear_combination this
  have hc : c ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at hx
    exact PS.rep_ne_zero x hx
  apply hxy
  rw [← PS.mk_rep x, ← PS.mk_rep y]
  exact (PS.mk_eq_mk_iff _ _).mpr ⟨Units.mk0 c hc, hx.symm⟩

omit [Fintype σ] in
/-- A linear form vanishing at `y` and not at `x`. -/
theorem exists_linear_separating {x y : PS σ} (hxy : x ≠ y) :
    ∃ ℓ : MvPolynomial σ ℂ, ℓ.IsHomogeneous 1 ∧ eval y.rep ℓ = 0 ∧ eval x.rep ℓ ≠ 0 := by
  obtain ⟨i, j, hij⟩ := exists_minor_ne_zero hxy
  refine ⟨C (y.rep j) * X i - C (y.rep i) * X j, ?_, ?_, ?_⟩
  · exact ((isHomogeneous_X ℂ i).C_mul _).sub ((isHomogeneous_X ℂ j).C_mul _)
  · simp only [map_sub, map_mul, eval_C, eval_X]
    ring
  · simp only [map_sub, map_mul, eval_C, eval_X]
    intro h
    apply hij
    linear_combination h

omit [Fintype σ] in
theorem isClosed_singleton (y : PS σ) : IsClosed ({y} : Set (PS σ)) := by
  set S : Set (MvPolynomial σ ℂ) :=
    {ℓ | ℓ.IsHomogeneous 1 ∧ eval y.rep ℓ = 0}
  have : ({y} : Set (PS σ)) = PS.zeroLocus S := by
    ext z
    simp only [Set.mem_singleton_iff, PS.zeroLocus, Set.mem_ofPred_eq]
    constructor
    · rintro rfl ℓ hℓ
      exact hℓ.2
    · intro h
      by_contra hzy
      obtain ⟨ℓ, hℓ, hy, hz⟩ := exists_linear_separating hzy
      exact hz (h ℓ ⟨hℓ, hy⟩)
  rw [this]
  exact PS.isClosed_zeroLocus fun ℓ hℓ => ⟨1, hℓ.1⟩

/-- `k` distinct points impose `k` conditions on forms of degree `k`. -/
theorem card_le_hilbertFn (F : Finset (PS σ)) : F.card ≤ hilbertFn (F : Set (PS σ)) F.card := by
  classical
  have hsep : ∀ z w : PS σ, ∃ ℓ : MvPolynomial σ ℂ, z ≠ w →
      ℓ.IsHomogeneous 1 ∧ eval w.rep ℓ = 0 ∧ eval z.rep ℓ ≠ 0 := by
    intro z w
    by_cases h : z = w
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨ℓ, hℓ⟩ := exists_linear_separating h
      exact ⟨ℓ, fun _ => hℓ⟩
  choose ℓ hℓ using hsep
  have hk : ∀ z : PS σ, ∃ k, z.rep k ≠ 0 := fun z => by
    by_contra! h'
    exact PS.rep_ne_zero z (funext h')
  choose k hk using hk
  set Q : PS σ → MvPolynomial σ ℂ := fun z => (∏ w ∈ F.erase z, ℓ z w) * X (k z)
  have hQhom : ∀ z ∈ F, (Q z).IsHomogeneous F.card := by
    intro z hz
    have h1 : (∏ w ∈ F.erase z, ℓ z w).IsHomogeneous (∑ w ∈ F.erase z, 1) :=
      IsHomogeneous.prod _ _ _ fun w hw => (hℓ z w (Finset.ne_of_mem_erase hw).symm).1
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
    have := h1.mul (isHomogeneous_X ℂ (k z))
    rwa [Finset.card_erase_add_one hz] at this
  have hQz : ∀ z, eval z.rep (Q z) ≠ 0 := by
    intro z
    simp only [Q, map_mul, map_prod, eval_X]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun w hw => ?_) (hk z)
    exact (hℓ z w (Finset.ne_of_mem_erase hw).symm).2.2
  have hQw : ∀ z, ∀ w ∈ F, w ≠ z → eval w.rep (Q z) = 0 := by
    intro z w hw hwz
    simp only [Q, map_mul, map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hwz, hw⟩)
      (hℓ z w hwz.symm).2.1, zero_mul]
  set v : F → homogeneousSubmodule σ ℂ F.card ⧸ vanishing (F : Set (PS σ)) F.card :=
    fun z => Submodule.Quotient.mk ⟨Q z, (mem_homogeneousSubmodule _ _).mpr (hQhom z z.2)⟩
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro t g hg z hz
    have hg' : ∑ i ∈ t, g i • (⟨Q i, (mem_homogeneousSubmodule _ _).mpr (hQhom i i.2)⟩ :
        homogeneousSubmodule σ ℂ F.card) ∈ vanishing (F : Set (PS σ)) F.card := by
      rw [← Submodule.ker_mkQ (vanishing (F : Set (PS σ)) F.card), LinearMap.mem_ker, map_sum]
      simp only [map_smul, Submodule.mkQ_apply]
      exact hg
    have := PS.mem_vanishing.mp hg' z (Finset.mem_coe.mpr z.2)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, smul_eval] at this
    rw [Finset.sum_eq_single z (fun i _ hiz => by
      rw [hQw i z z.2 (fun h => hiz (Subtype.ext h).symm), mul_zero])
      (fun h => absurd hz h)] at this
    exact (mul_eq_zero.mp this).resolve_right (hQz z)
  have := hli.fintype_card_le_finrank
  simpa [hilbertFn] using this

/-- An irreducible set of dimension `0` is a point. -/
theorem eq_singleton_of_dim_eq_zero {S : Set (PS σ)} (hi : IsIrreducible S)
    (h0 : dim S = 0) : ∃ x, S = {x} := by
  classical
  obtain ⟨C, -, hC⟩ := exists_bound S
  rw [h0] at hC
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hF⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈C⌉₊ + 1)
    have h1 := (card_le_hilbertFn F).trans (S6b.hilbertFn_mono hFS F.card)
    have h2 := hC F.card
    rw [pow_zero, mul_one] at h2
    have h3 : (F.card : ℝ) ≤ C := (Nat.cast_le.mpr h1).trans h2
    rw [hF] at h3
    push_cast at h3
    linarith [Nat.le_ceil C]
  obtain ⟨z, hz, hSz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hi)
    (hfin.toFinset.image fun x => ({x} : Set (PS σ)))
    (by
      intro z hz
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      exact isClosed_singleton x)
    (by
      intro x hx
      exact Set.mem_sUnion.mpr ⟨{x}, by simp [hx], rfl⟩)
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
  refine ⟨x, subset_antisymm hSz ?_⟩
  obtain ⟨y, hy⟩ := hi.nonempty
  rw [Set.singleton_subset_iff]
  rwa [← hSz hy]

/-- `dim_inter_lt` (S6a), for a hypersurface meeting `S`, also when `dim S = 0`. -/
theorem dim_inter_lt' {S : Set (PS σ)} (hS : IsClosed S) (hi : IsIrreducible S)
    {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n) (hne : ¬S ⊆ PS.zeroLocus {p})
    (hmeet : (S ∩ PS.zeroLocus {p}).Nonempty) : dim (S ∩ PS.zeroLocus {p}) < dim S := by
  rcases Nat.eq_zero_or_pos (dim S) with h0 | hpos
  · obtain ⟨x, rfl⟩ := eq_singleton_of_dim_eq_zero hi h0
    obtain ⟨y, hy, hyp⟩ := hmeet
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact absurd (Set.singleton_subset_iff.mpr hyp) hne
  · exact dim_inter_lt S hS hi p n hp hne hpos

/-- **Strict monotonicity of the dimension** on closed sets inside an irreducible closed
set. -/
theorem dim_lt_of_ssubset {Y Y' : Set (PS σ)} (hY : IsClosed Y) (hY' : IsClosed Y')
    (hi : IsIrreducible Y') (hne : Y.Nonempty) (hsub : Y ⊆ Y') (hneq : Y ≠ Y') :
    dim Y < dim Y' := by
  obtain ⟨y', hy'Y', hy'Y⟩ : ∃ y' ∈ Y', y' ∉ Y := by
    by_contra! h
    exact hneq (subset_antisymm hsub h)
  obtain ⟨S, hS, rfl⟩ := PS.isClosed_iff.mp hY
  obtain ⟨p, hpS, hp⟩ : ∃ p ∈ S, eval y'.rep p ≠ 0 := by
    by_contra! h
    exact hy'Y h
  obtain ⟨n, hn⟩ := hS p hpS
  have hsub' : PS.zeroLocus S ⊆ Y' ∩ PS.zeroLocus {p} :=
    fun x hx => ⟨hsub hx, fun q hq => by rw [Set.mem_singleton_iff.mp hq]; exact hx p hpS⟩
  have hnot : ¬Y' ⊆ PS.zeroLocus {p} := fun h => hp (h hy'Y' p rfl)
  exact (S6b.dim_mono hsub').trans_lt
    (dim_inter_lt' hY' hi hn hnot (hne.mono hsub'))

end S7b

end

end SectionConjecture.Masser
