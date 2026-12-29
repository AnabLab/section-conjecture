import SectionConjecture.Standard.CyclicNormGalois
import SectionConjecture.Standard.ResidueRefinement

/-!
# Decomposition groups acting on constants through a pro-`ℓ` group

Let `W` be a valuation ring of an algebraically closed field `Ω`, of residue characteristic `p`,
and `E` a closed subgroup of the decomposition group of `W` in `Gal(Ω/F)`, with fixed field `M`.
Suppose that `E` acts on the algebraic closure `k̄` of a `p`-adic field `k ⊆ F` through a pro-`ℓ`
group, `ℓ ≠ p`, and that the value of some `a ∈ kˣ` is not divisible by `ℓ` in the value group of
`M`. Then `M k̄` is generated over the unramified extension `M(μ)`, for the roots of unity of order
prime to `p`, by the elements `a^{1/ℓⁿ}`, and these generate totally ramified extensions. So an
element of `E` that acts trivially on the residue field of `k̄` acts trivially on that of `M k̄`
(`sub_mem_nonunits_of_forall`).

This is the case in which `e(α/v)` is prime to `ℓ` in the proof of Theorem 25 of F. Pop and
J. Stix, arXiv:1111.1354v1, §4.5, p. 17. For the structure of tamely ramified extensions see
J.-P. Serre, *Local Fields*, Chapter IV, §2.
-/

namespace SectionConjecture.Standard.TameDecomposition

open IntermediateField CyclicNorm

section Values

variable {Ω : Type*} [Field Ω] (W : ValuationSubring Ω)

/-- If a sum of elements with pairwise different values lies in `W`, so does every summand. -/
theorem le_valuation_sum {ι : Type*} (s : Finset ι) (t : ι → Ω)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → t i ≠ 0 → W.valuation (t i) ≠ W.valuation (t j)) {i : ι}
    (hi : i ∈ s) : W.valuation (t i) ≤ W.valuation (∑ j ∈ s, t j) := by
  classical
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun i => W.valuation (t i)) ⟨i, hi⟩
  rcases eq_or_ne (t m) 0 with h0 | h0
  · have := hmax i hi
    rw [h0, map_zero, le_zero_iff] at this
    rw [this]
    exact zero_le
  · rw [Valuation.map_sum_eq_of_lt W.valuation hm fun j hj => ?_]
    · exact hmax i hi
    · simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
      exact lt_of_le_of_ne (hmax j hj.1) (h m hm j hj.1 (Ne.symm hj.2) h0).symm

/-- Suppose that `v(a)` is not divisible by `ℓ` in the value group of the field `N`, and
`b ^ ℓⁿ = a`. Then `v(b)ᵐ` is not the value of an element of `N` for `0 < m < ℓⁿ`. -/
theorem valuation_pow_mul_ne_one {F : Type*} [Field F] [Algebra F Ω] (N : IntermediateField F Ω)
    {ℓ : ℕ} (hℓ : ℓ.Prime) {a : Ω} (haN : a ∈ N)
    (ha : ∀ y ∈ N, y ≠ 0 → W.valuation (a * y ^ ℓ) ≠ 1) (ha0 : a ≠ 0) {b : Ω} {n m : ℕ}
    (hb : b ^ ℓ ^ n = a) (hm0 : 0 < m) (hm : m < ℓ ^ n) {h : Ω} (hh : h ∈ N) :
    W.valuation b ^ m * W.valuation h ≠ 1 := by
  intro heq
  obtain ⟨r, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0.ne' ℓ hℓ.ne_one
  have hrn : r < n := by
    by_contra! hle
    refine hm.not_ge ((Nat.pow_le_pow_right hℓ.pos hle).trans (Nat.le_mul_of_pos_right _ ?_))
    exact Nat.pos_of_ne_zero fun h => hm' (h ▸ dvd_zero ℓ)
  obtain ⟨q, rfl⟩ : ∃ q, n = r + (q + 1) := ⟨n - r - 1, by omega⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact ha0 (by rw [← hb, zero_pow (pow_ne_zero _ hℓ.ne_zero)])
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp at heq
  -- `β = b ^ ℓ ^ (r + q)` has `β ^ ℓ = a` and `v(β) ^ m'` is a value of `N`
  set β := b ^ ℓ ^ (r + q) with hβ
  have hβ0 : β ≠ 0 := pow_ne_zero _ hb0
  have hβa : β ^ ℓ = a := by rw [hβ, ← pow_mul, ← pow_succ, add_assoc, hb]
  have h1 : W.valuation (β ^ m' * h ^ ℓ ^ q) = 1 := by
    have := congrArg (· ^ ℓ ^ q) heq
    simp only [one_pow, mul_pow] at this
    rw [map_mul, map_pow, hβ, map_pow, map_pow W.valuation h, ← this]
    congr 1
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  clear_value β
  clear hβ
  have hcop : ℓ.Coprime m' := hℓ.coprime_iff_not_dvd.mpr hm'
  -- so `v(β)` is a value of `N`
  set y := (a ^ (ℓ.gcdA m') * (h ^ ℓ ^ q)⁻¹ ^ (ℓ.gcdB m'))⁻¹ with hy
  have hyN : y ∈ N := inv_mem (mul_mem (zpow_mem haN _) (zpow_mem (inv_mem (pow_mem hh _)) _))
  have hy0 : y ≠ 0 := inv_ne_zero (mul_ne_zero (zpow_ne_zero _ ha0)
    (zpow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hh0))))
  have h2 : W.valuation (β * y) = 1 := by
    have h3 : W.valuation (h ^ ℓ ^ q)⁻¹ = W.valuation (β ^ m') := by
      rw [map_inv₀]
      rw [map_mul] at h1
      exact (eq_inv_of_mul_eq_one_left h1).symm
    have hvβ : W.valuation β ≠ 0 := (Valuation.ne_zero_iff _).mpr hβ0
    have h4 : W.valuation β = W.valuation β ^ (ℓ * ℓ.gcdA m' + m' * ℓ.gcdB m' : ℤ) := by
      rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one, zpow_one]
    rw [map_mul, hy, map_inv₀, map_mul, map_zpow₀, map_zpow₀, h3, ← hβa, map_pow, map_pow,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hvβ, ← h4,
      mul_inv_cancel₀ hvβ]
  refine ha y hyN hy0 ?_
  rw [← hβa, ← mul_pow, map_pow, h2, one_pow]

/-- An element of `N(b)` in `W` is congruent to an element of `N`. -/
theorem exists_sub_mem_of_mem_adjoin {F : Type*} [Field F] [Algebra F Ω]
    (N : IntermediateField F Ω) {ℓ : ℕ} (hℓ : ℓ.Prime) {a : Ω} (haN : a ∈ N)
    (ha : ∀ y ∈ N, y ≠ 0 → W.valuation (a * y ^ ℓ) ≠ 1) (ha0 : a ≠ 0) {b : Ω} {n : ℕ}
    (hb : b ^ ℓ ^ n = a) {x : Ω} (hx : x ∈ N⟮b⟯) (hxW : x ∈ W) :
    ∃ f ∈ N, x - f ∈ W.nonunits := by
  have hpos : 0 < ℓ ^ n := pow_pos hℓ.pos n
  let P : Polynomial N := Polynomial.X ^ ℓ ^ n - Polynomial.C ⟨a, haN⟩
  have hPm : P.Monic := Polynomial.monic_X_pow_sub_C _ hpos.ne'
  have hPb : Polynomial.aeval b P = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hb]
    exact sub_self a
  have hint : IsIntegral N b := ⟨P, hPm, hPb⟩
  obtain ⟨g, hg⟩ : ∃ g : Polynomial N, Polynomial.aeval b g = x := by
    have : x ∈ Algebra.adjoin N {b} := by
      rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
      exact hx
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at this
  let f := g %ₘ P
  have hfx : Polynomial.aeval b f = x := by rw [Polynomial.aeval_modByMonic_eq_self_of_root hPb, hg]
  have hfdeg : f.natDegree < ℓ ^ n := by
    have h1 := Polynomial.natDegree_modByMonic_lt g hPm (fun h => ?_)
    · rwa [Polynomial.natDegree_X_pow_sub_C] at h1
    · have := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_one] at this
      omega
  let t : ℕ → Ω := fun i => (f.coeff i : Ω) * b ^ i
  have hsum : ∑ i ∈ Finset.range (ℓ ^ n), t i = x := by
    rw [← hfx, Polynomial.aeval_eq_sum_range' hfdeg]
    exact Finset.sum_congr rfl fun i _ => rfl
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact ha0 (by rw [← hb, zero_pow hpos.ne'])
  have hvb : W.valuation b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb0
  have hdist {i j : ℕ} (hij : i < j) (hj : j < ℓ ^ n) (hi0 : t i ≠ 0) :
      W.valuation (t i) ≠ W.valuation (t j) := by
    intro h
    have hci : (f.coeff i : Ω) ≠ 0 := left_ne_zero_of_mul hi0
    refine valuation_pow_mul_ne_one W N hℓ haN ha ha0 hb (m := j - i) (Nat.sub_pos_of_lt hij)
      (by omega) (h := f.coeff j / f.coeff i) (div_mem (f.coeff j).2 (f.coeff i).2) ?_
    simp only [t, map_mul, map_pow] at h
    have hvi : W.valuation (f.coeff i : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr hci
    rw [map_div₀, ← mul_div_assoc, div_eq_one_iff_eq hvi]
    refine mul_right_cancel₀ (pow_ne_zero i hvb) ?_
    rw [h, mul_right_comm, ← pow_add, Nat.sub_add_cancel hij.le, mul_comm]
  have hle (i : ℕ) (hi : i ∈ Finset.range (ℓ ^ n)) : W.valuation (t i) ≤ 1 := by
    refine (le_valuation_sum W _ t (fun i hi j hj hne hi0 => ?_) hi).trans ?_
    · rcases lt_or_gt_of_ne hne with h | h
      · exact hdist h (Finset.mem_range.mp hj) hi0
      · intro heq
        have hj0 : t j ≠ 0 := by
          rw [← Valuation.ne_zero_iff W.valuation, ← heq]
          exact (Valuation.ne_zero_iff _).mpr hi0
        exact hdist h (Finset.mem_range.mp hi) hj0 heq.symm
    · rw [hsum]
      exact (W.valuation_le_one_iff x).mpr hxW
  refine ⟨f.coeff 0, (f.coeff 0).2, ?_⟩
  have h0 : (0 : ℕ) ∈ Finset.range (ℓ ^ n) := Finset.mem_range.mpr hpos
  rw [← hsum, ← Finset.add_sum_erase _ _ h0]
  simp only [t, pow_zero, mul_one, add_sub_cancel_left]
  refine sum_mem fun i hi => ?_
  rw [Finset.mem_erase] at hi
  rw [W.mem_nonunits_iff]
  refine lt_of_le_of_ne (hle i hi.2) fun h => ?_
  refine valuation_pow_mul_ne_one W N hℓ haN ha ha0 hb (Nat.pos_of_ne_zero hi.1)
    (Finset.mem_range.mp hi.2) (f.coeff i).2 ?_
  rw [mul_comm, ← map_pow, ← map_mul]
  exact h

end Values

section Unramified

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [CharZero Ω]
  [IsGalois F Ω] (W : ValuationSubring Ω) {p : ℕ} [Fact p.Prime] (hp : (p : Ω) ∈ W.nonunits)
  (M : IntermediateField F Ω) (hM : ∀ σ ∈ M.fixingSubgroup, ∀ x ∈ W, σ x ∈ W)

include hp hM in
/-- The extension `M(ζ)/M` for a root of unity `ζ` of order prime to `p` does not change the value
group. -/
theorem exists_valuation_eq_of_mem_adjoin {ζ : Ω} {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n)
    (hζ : IsPrimitiveRoot ζ n) {f : Ω} (hf : f ∈ M⟮ζ⟯) (hf0 : f ≠ 0) :
    ∃ y ∈ M, W.valuation y = W.valuation f := by
  classical
  have hint : IsIntegral M ζ := isIntegral_of_isPrimitiveRoot hn hζ
  let pb := adjoin.powerBasis hint
  let c := pb.basis.repr ⟨f, hf⟩
  have hsum : ∑ i, (c i : Ω) * ζ ^ (i : ℕ) = f := by
    have h1 := congrArg (algebraMap M⟮ζ⟯ Ω) (pb.basis.sum_repr ⟨f, hf⟩)
    rw [map_sum] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    rw [Algebra.smul_def, map_mul, pb.basis_eq_pow, map_pow]
    rfl
  have hne : (Finset.univ : Finset (Fin pb.dim)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    by_contra h
    rw [not_nonempty_iff] at h
    exact hf0 (by rw [← hsum, Finset.univ_eq_empty, Finset.sum_empty])
  obtain ⟨j, -, hmax⟩ := Finset.univ.exists_max_image (fun i => W.valuation (c i : Ω)) hne
  have hcj : (c j : Ω) ≠ 0 := by
    intro h0
    refine hf0 ?_
    rw [← hsum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := hmax i hi
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    rw [this, zero_mul]
  have hvc : W.valuation (c j : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr hcj
  have hζ1 := valuation_eq_one_of_pow_eq_one W hn hζ.pow_eq_one
  let d : Fin pb.dim → M := fun i => c i / c j
  have hdW (i : Fin pb.dim) : (d i : Ω) ∈ W := by
    rw [← W.valuation_le_one_iff]
    change W.valuation ((c i : Ω) / c j) ≤ 1
    rw [map_div₀]
    exact div_le_one_of_le₀ (hmax i (Finset.mem_univ i)) zero_le
  have hζW : ζ ∈ W := (W.valuation_le_one_iff ζ).mp hζ1.le
  have hfd : f / c j = ∑ i, (d i : Ω) * ζ ^ (i : ℕ) := by
    rw [← hsum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = ((c i : Ω) / c j) * _
    rw [div_mul_eq_mul_div]
  have hfW : f / c j ∈ W := by
    rw [hfd]
    exact sum_mem fun i _ => mul_mem (hdW i) (pow_mem hζW _)
  refine ⟨c j, (c j).2, ?_⟩
  by_contra hval
  have hnon : f / c j ∈ W.nonunits := by
    rw [W.mem_nonunits_iff]
    refine lt_of_le_of_ne ((W.valuation_le_one_iff _).mpr hfW) fun h => hval ?_
    rw [map_div₀, div_eq_one_iff_eq hvc] at h
    exact h.symm
  -- the reduction of `∑ dᵢ Xⁱ` has too many zeros
  let R := IsLocalRing.residue W
  let g : Polynomial (IsLocalRing.ResidueField W) :=
    ∑ i : Fin pb.dim, Polynomial.C (R ⟨d i, hdW i⟩) * Polynomial.X ^ (i : ℕ)
  have hgcoeff : g.coeff j = 1 := by
    have h1 : g.coeff j = R ⟨d j, hdW j⟩ := by
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [show ¬ (j : ℕ) = i from fun h => hij (Fin.ext h.symm)]
      · simp
    rw [h1, ← map_one R]
    refine congrArg R (Subtype.ext ?_)
    change ((c j : Ω) / c j) = 1
    exact div_self hcj
  have hgdeg : g.degree < pb.dim := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast i.2)
  let roots := (minpoly M ζ).rootSet Ω
  have hrootσ (r : roots) : ∃ σ : Ω ≃ₐ[M] Ω, σ ζ = r :=
    minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic ζ)
      ((Polynomial.mem_rootSet.mp r.2).2)
  have hσW (σ : Ω ≃ₐ[M] Ω) (x : Ω) (hx : x ∈ W) : σ x ∈ W :=
    hM (σ.restrictScalars F) ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      fun m hm => σ.commutes ⟨m, hm⟩) x hx
  have hrW (r : roots) : (r : Ω) ∈ W := by
    obtain ⟨σ, hσ⟩ := hrootσ r
    exact hσ ▸ hσW σ ζ hζW
  have hrn (r : roots) : (r : Ω) ^ n = 1 := by
    obtain ⟨σ, hσ⟩ := hrootσ r
    rw [← hσ, ← map_pow, hζ.pow_eq_one, map_one]
  have hnW := valuation_natCast_eq_one W hp hpn
  have hinj : Function.Injective fun r : roots => R ⟨r, hrW r⟩ := by
    intro r r' h
    have h1 := (sub_mem_nonunits_iff W (hrW r) (hrW r')).mpr h
    have h2 := valuation_eq_one_of_pow_eq_one W hn (hrn r')
    have h0 : (r' : Ω) ≠ 0 := fun h => by simp [h] at h2
    refine Subtype.ext ((div_eq_one_iff_eq h0).mp (eq_one_of_pow_eq_one W hnW ?_ ?_))
    · rw [div_pow, hrn, hrn, div_one]
    · rw [W.mem_nonunits_iff] at h1 ⊢
      rwa [div_sub_one h0, map_div₀, h2, div_one]
  have hgroot (r : roots) : g.eval (R ⟨r, hrW r⟩) = 0 := by
    obtain ⟨σ, hσ⟩ := hrootσ r
    have h1 : σ (f / c j) ∈ W.nonunits :=
      smul_mem_nonunits (G := Ω ≃ₐ[M] Ω) W (fun σ x hx => hσW σ x hx) σ hnon
    have h2 : σ (f / c j) = ∑ i, (d i : Ω) * (r : Ω) ^ (i : ℕ) := by
      rw [hfd, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hσ]
      exact congrArg (· * _) (σ.commutes (d i))
    have h3 : (∑ i, (⟨d i, hdW i⟩ : W) * ⟨r, hrW r⟩ ^ (i : ℕ) : W) = σ (f / c j) := by
      rw [h2]
      simp
    rw [← h3] at h1
    have h4 := (mem_nonunits_iff_residue W (Subtype.prop _)).mp h1
    rw [← h4]
    simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Subtype.coe_eta, map_sum, map_mul, map_pow, R]
  have hcard : Fintype.card roots = pb.dim := by
    rw [Polynomial.card_rootSet_eq_natDegree (minpoly.irreducible hint).separable
      (IsAlgClosed.splits _)]
    rfl
  have hg0 : g = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := (Finset.univ : Finset roots))
      (v := fun r : roots => R ⟨r, hrW r⟩) hinj.injOn ?_ fun r _ => hgroot r
    rw [Finset.card_univ, hcard]
    exact hgdeg
  rw [hg0, Polynomial.coeff_zero] at hgcoeff
  exact zero_ne_one hgcoeff

end Unramified

section Tame

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] [IsAlgClosed Ω] [CharZero Ω] (W : ValuationSubring Ω) {p ℓ : ℕ}
  [Fact p.Prime] [Fact ℓ.Prime]

omit [IsAlgClosed Ω] [CharZero Ω] in
/-- **Tame inertia.** Let `τ` act on the elements algebraic over `k` with orbits of `ℓ`-power
length, trivially on their residues, and fix the roots `a^{1/ℓⁿ}`. If the values of these elements
are commensurable with `v(a)`, then `τ` fixes them all. -/
theorem apply_eq_of_tame (hp : (p : Ω) ∈ W.nonunits) (hℓp : ℓ ≠ p) (τ : Ω ≃ₐ[F] Ω)
    (hτW : ∀ x ∈ W, τ x ∈ W)
    (hτres : ∀ c, IsAlgebraic k c → c ∈ W → τ c - c ∈ W.nonunits)
    (hτpro : ∀ c, IsAlgebraic k c → ∃ r : ℕ, (τ ^ ℓ ^ r) c = c) {a : Ω} (ha0 : a ≠ 0)
    (haalg : IsAlgebraic k a)
    (hval : ∀ c, IsAlgebraic k c → c ≠ 0 →
      ∃ (N : ℕ) (j : ℤ), 0 < N ∧ W.valuation c ^ N = W.valuation a ^ j)
    {b : ℕ → Ω} (hb : ∀ n, b n ^ ℓ ^ n = a) (hτb : ∀ n, τ (b n) = b n) {c : Ω}
    (hc : IsAlgebraic k c) : τ c = c := by
  have hℓ : ℓ.Prime := Fact.out
  have hℓW : W.valuation (ℓ : Ω) = 1 := valuation_natCast_eq_one W hp
    fun h => hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).mp h).symm
  have halgτ {c : Ω} (hc : IsAlgebraic k c) (n : ℕ) : IsAlgebraic k ((τ ^ n) c) :=
    hc.algHom (((τ ^ n).toAlgHom.restrictScalars k) : Ω →ₐ[k] Ω)
  have hτpowW (n : ℕ) (x : Ω) (hx : x ∈ W) : (τ ^ n) x ∈ W := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply]; exact hτW _ ih
  have hτpowres (n : ℕ) {c : Ω} (hc : IsAlgebraic k c) (hcW : c ∈ W) :
      (τ ^ n) c - c ∈ W.nonunits := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply]
      have := add_mem (hτres _ (halgτ hc n) (hτpowW n c hcW)) ih
      simpa using this
  -- quotients `τ d / d` are `≡ 1`
  have hquot {d : Ω} (hd : IsAlgebraic k d) (hd0 : d ≠ 0) : τ d / d - 1 ∈ W.nonunits := by
    obtain ⟨r, hr⟩ := hτpro d hd
    obtain ⟨N, j, hN, hNj⟩ := hval d hd hd0
    obtain ⟨n, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' ℓ hℓ.ne_one
    set q := τ d / d with hq
    have hq0 : q ≠ 0 := div_ne_zero ((map_ne_zero τ).mpr hd0) hd0
    have hqalg : IsAlgebraic k q := by
      rw [hq, div_eq_mul_inv]
      exact (by simpa using halgτ hd 1 : IsAlgebraic k (τ d)).mul hd.inv
    have hb0 : b n ≠ 0 := by
      intro h
      exact ha0 (by rw [← hb n, h, zero_pow (pow_ne_zero _ hℓ.ne_zero)])
    have hbalg : IsAlgebraic k (b n) := by
      refine IsAlgebraic.of_pow (pow_pos hℓ.pos n) ?_
      rw [hb]
      exact haalg
    set e := d ^ m / b n ^ j with he
    have he0 : e ≠ 0 := div_ne_zero (pow_ne_zero _ hd0) (zpow_ne_zero _ hb0)
    have hvb : W.valuation (b n) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb0
    have hve : W.valuation e = 1 := by
      refine (pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero n hℓ.ne_zero)).mp ?_
      rw [he, map_div₀, map_pow, map_zpow₀, div_pow, ← pow_mul, mul_comm m, hNj, ← hb n, map_pow,
        ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm j]
      exact div_self (zpow_ne_zero _ hvb)
    have hτe : τ e = q ^ m * e := by
      rw [he, map_div₀, map_pow, map_zpow₀, hτb, hq, div_pow]
      field_simp
    have healg : IsAlgebraic k e := mem_algebraicClosure_iff.mp
      (div_mem (pow_mem (mem_algebraicClosure_iff.mpr hd) m)
        (zpow_mem (mem_algebraicClosure_iff.mpr hbalg) j))
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hm (dvd_zero ℓ)
    have h1 : q ^ m - 1 ∈ W.nonunits := by
      have h2 := hτres e healg ((W.valuation_le_one_iff e).mp hve.le)
      rw [hτe, ← sub_one_mul, W.mem_nonunits_iff, map_mul, hve, mul_one] at h2
      exact W.mem_nonunits_iff.mpr h2
    have hvq : W.valuation q = 1 := by
      have := valuation_eq_one_of_sub_mem W h1 (map_one _)
      rw [map_pow] at this
      exact (pow_eq_one_iff_of_nonneg zero_le hm0).mp this
    have hqW : q ∈ W := (W.valuation_le_one_iff q).mp hvq.le
    have hprod (n : ℕ) : ∏ i ∈ Finset.range n, (τ ^ i) q = (τ ^ n) d / d := by
      induction n with
      | zero => simp [hd0]
      | succ n ih =>
        have h0 : (τ ^ n) d ≠ 0 := (map_ne_zero _).mpr hd0
        rw [Finset.prod_range_succ, ih, hq, map_div₀, pow_succ, AlgEquiv.mul_apply]
        field_simp
    have h2 : q ^ ℓ ^ r - 1 ∈ W.nonunits := by
      have h3 := prod_sub_prod_mem W (Finset.range (ℓ ^ r)) (a := fun i => (τ ^ i) q)
        (b := fun _ => q) (fun i _ => hτpowW i q hqW) (fun _ _ => hqW)
        fun i _ => hτpowres i hqalg hqW
      rw [hprod, hr, div_self hd0, Finset.prod_const, Finset.card_range] at h3
      have := neg_mem h3
      rwa [neg_sub] at this
    -- `q ^ m ≡ 1` and `q ^ ℓ ^ r ≡ 1`
    have hcop : Nat.Coprime m (ℓ ^ r) :=
      ((hℓ.coprime_iff_not_dvd.mpr hm).symm.pow_right r)
    rw [← map_one (algebraMap Ω Ω)] at h1 h2
    have h3 := (sub_mem_nonunits_iff W (pow_mem hqW m) W.one_mem).mp h1
    have h4 := (sub_mem_nonunits_iff W (pow_mem hqW _) W.one_mem).mp h2
    refine (sub_mem_nonunits_iff W hqW W.one_mem).mpr ?_
    set Q := IsLocalRing.residue W ⟨q, hqW⟩
    have h5 : Q ^ m = 1 := h3.trans (map_one _)
    have h6 : Q ^ ℓ ^ r = 1 := h4.trans (map_one _)
    have h7 : orderOf Q ∣ 1 := hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h5)
      (orderOf_dvd_of_pow_eq_one h6)
    exact (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h7)).trans (map_one _).symm
  -- the difference of `c` and its average has trace zero
  obtain ⟨r, hr⟩ := hτpro c hc
  set L := ℓ ^ r with hL
  have hLW : W.valuation (L : Ω) = 1 := by rw [hL, Nat.cast_pow, map_pow, hℓW, one_pow]
  have hL0 : (L : Ω) ≠ 0 := fun h => by simp [h] at hLW
  set s := ∑ i ∈ Finset.range L, (τ ^ i) c with hs
  have hτs : τ s = s := by
    rw [hs, map_sum]
    have h1 := Finset.sum_range_succ (fun i => (τ ^ i) c) L
    have h2 := Finset.sum_range_succ' (fun i => (τ ^ i) c) L
    rw [h1, hr, pow_zero, AlgEquiv.one_apply] at h2
    rw [add_right_cancel h2]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ', AlgEquiv.mul_apply]
  have hτs' (n : ℕ) : (τ ^ n) s = s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hτs]
  set d := c - s / L with hd
  have hsum : ∑ i ∈ Finset.range L, (τ ^ i) d = 0 := by
    simp_rw [hd, map_sub, map_div₀, hτs', map_natCast]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hs]
    field_simp
    simp
  have hd0 : d = 0 := by
    by_contra hd0
    have hsalg : IsAlgebraic k s := by
      rw [hs]
      exact isAlgebraic_iff_isIntegral.mpr
        (IsIntegral.sum _ fun i _ => isAlgebraic_iff_isIntegral.mp (halgτ hc i))
    have hdalg : IsAlgebraic k d := by
      rw [hd, div_eq_mul_inv]
      exact hc.sub (hsalg.mul (isAlgebraic_natCast L).inv)
    have hq (i : ℕ) : (τ ^ i) d / d - 1 ∈ W.nonunits := by
      induction i with
      | zero => simp [hd0]
      | succ i ih =>
        have h1 := hquot (halgτ hdalg i) ((map_ne_zero (τ ^ i)).mpr hd0)
        have h0 : (τ ^ i) d ≠ 0 := (map_ne_zero _).mpr hd0
        have h2 : (τ ^ i) d / d ∈ W := by simpa using add_mem (mem_of_mem_nonunits W ih) W.one_mem
        have h3 := add_mem (mul_mem_nonunits W h2 h1) ih
        have h4 : (τ ^ (i + 1)) d / d - 1 = (τ ^ i) d / d * (τ ((τ ^ i) d) / (τ ^ i) d - 1) +
            ((τ ^ i) d / d - 1) := by
          rw [pow_succ', AlgEquiv.mul_apply]
          field_simp
          ring
        rwa [h4]
    have h1 : ∑ i ∈ Finset.range L, ((τ ^ i) d / d - 1) = -(L : Ω) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum]
      simp
    have h2 : -(L : Ω) ∈ W.nonunits := h1 ▸ sum_mem fun i _ => hq i
    rw [W.mem_nonunits_iff, Valuation.map_neg, hLW] at h2
    exact h2.false
  have hcs : c = s / L := sub_eq_zero.mp hd0
  rw [hcs, map_div₀, hτs, map_natCast]

/-- The Teichmüller lift: an element with `c ^ pⁿ ≡ c` is congruent to a root of `X ^ pⁿ - X`. -/
theorem exists_pow_eq_self_sub_mem {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) {q : ℕ} (hq : 1 < q) {c : Ω} (h : c ^ q - c ∈ W.nonunits) :
    ∃ ζ : Ω, ζ ^ q = ζ ∧ c - ζ ∈ W.nonunits := by
  classical
  let P : Polynomial Ω := Polynomial.X ^ q - Polynomial.X
  have hPm : P.Monic := Polynomial.monic_X_pow_sub (by simpa using hq)
  have hP : P = (P.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hPm
  by_contra! hne
  have hall : ∀ r ∈ P.roots, 1 ≤ W.valuation (c - r) := by
    intro r hr
    have h1 := (Polynomial.mem_roots hPm.ne_zero).mp hr
    have h2 := hne r (by simpa [P, sub_eq_zero] using h1)
    rwa [W.mem_nonunits_iff, not_lt] at h2
  have h1 : W.valuation (c ^ q - c) = (P.roots.map fun r => W.valuation (c - r)).prod := by
    have h2 : c ^ q - c = P.eval c := by simp [P]
    rw [h2]
    conv_lhs => rw [hP]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, map_multiset_prod, Multiset.map_map]
    simp
  have h3 : 1 ≤ (P.roots.map fun r => W.valuation (c - r)).prod :=
    Multiset.one_le_prod_of_one_le (by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
      exact hall r hr)
  rw [W.mem_nonunits_iff, h1] at h
  exact h.not_ge h3

/-- **Case A.** Let `M` be the fixed field of a group that stabilizes `W` and acts on the elements
algebraic over `k` with orbits of `ℓ`-power length. If the value of `a ∈ k` is not divisible by `ℓ`
in the value group of `M`, then an element of the group that acts trivially on the residues of the
elements algebraic over `k` does so on those of the field that they generate over `M`. -/
theorem sub_mem_nonunits_of_forall [IsGalois F Ω] (hp : (p : Ω) ∈ W.nonunits) (hℓp : ℓ ≠ p)
    (M : IntermediateField F Ω) (hM : ∀ σ ∈ M.fixingSubgroup, ∀ x ∈ W, σ x ∈ W)
    (hres : ∀ c, IsAlgebraic k c → c ∈ W → ∃ n, 0 < n ∧ c ^ p ^ n - c ∈ W.nonunits)
    (hpro : ∀ σ ∈ M.fixingSubgroup, ∀ c, IsAlgebraic k c → ∃ r : ℕ, (σ ^ ℓ ^ r) c = c)
    {a : Ω} (haM : a ∈ M) (ha0 : a ≠ 0) (haalg : IsAlgebraic k a)
    (ha : ∀ y ∈ M, y ≠ 0 → W.valuation (a * y ^ ℓ) ≠ 1)
    (hval : ∀ c, IsAlgebraic k c → c ≠ 0 →
      ∃ (N : ℕ) (j : ℤ), 0 < N ∧ W.valuation c ^ N = W.valuation a ^ j)
    {x : Ω} (hxW : x ∈ W)
    (hx : ∀ σ ∈ M.fixingSubgroup, (∀ c, IsAlgebraic k c → σ c = c) → σ x = x)
    {τ : Ω ≃ₐ[F] Ω} (hτ : τ ∈ M.fixingSubgroup)
    (hτres : ∀ c, IsAlgebraic k c → c ∈ W → τ c - c ∈ W.nonunits) :
    τ x - x ∈ W.nonunits := by
  classical
  have hpp : p.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  let I := {n : ℕ // 0 < n ∧ ¬ p ∣ n}
  have : Nonempty I := ⟨⟨1, one_pos, hpp.one_lt.ne' ∘ Nat.dvd_one.mp⟩⟩
  have hζ (n : I) : ∃ ζ : Ω, IsPrimitiveRoot ζ n.1 := by
    have : NeZero n.1 := ⟨n.2.1.ne'⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot Ω n.1
  choose ζ hζ using hζ
  have hmem (n : I) {z : Ω} (hz : z ^ n.1 = 1) : z ∈ M⟮ζ n⟯ := by
    have : NeZero n.1 := ⟨n.2.1.ne'⟩
    obtain ⟨i, -, rfl⟩ := (hζ n).eq_pow_of_pow_eq_one hz
    exact pow_mem (mem_adjoin_simple_self M _) i
  have hdir : Directed (· ≤ ·) fun n : I => M⟮ζ n⟯ := by
    intro m n
    refine ⟨⟨m.1 * n.1, Nat.mul_pos m.2.1 n.2.1, fun h =>
      (hpp.dvd_mul.mp h).elim m.2.2 n.2.2⟩, ?_, ?_⟩
    · exact adjoin_simple_le_iff.mpr (hmem _ (by rw [pow_mul, (hζ m).pow_eq_one, one_pow]))
    · exact adjoin_simple_le_iff.mpr (hmem _ (by rw [pow_mul', (hζ n).pow_eq_one, one_pow]))
  let R : IntermediateField M Ω := ⨆ n : I, M⟮ζ n⟯
  have hmemR {z : Ω} : z ∈ R ↔ ∃ n : I, z ∈ M⟮ζ n⟯ := by
    rw [← SetLike.mem_coe, coe_iSup_of_directed hdir, Set.mem_iUnion]
    rfl
  -- the value group of `R` is that of `M`
  have haR : ∀ y ∈ R, y ≠ 0 → W.valuation (a * y ^ ℓ) ≠ 1 := by
    intro y hy hy0 h1
    obtain ⟨n, hn⟩ := hmemR.mp hy
    obtain ⟨y', hy', hyy⟩ :=
      exists_valuation_eq_of_mem_adjoin W hp M hM n.2.1 n.2.2 (hζ n) hn hy0
    refine ha y' hy' ?_ ?_
    · rw [← Valuation.ne_zero_iff W.valuation, hyy]
      exact (Valuation.ne_zero_iff _).mpr hy0
    · rwa [map_mul, map_pow, hyy, ← map_pow, ← map_mul]
  have haR' : a ∈ R := R.algebraMap_mem ⟨a, haM⟩
  -- the roots `b n` of `a`
  have hroot (z : Ω) : ∃ y : Ω, y ^ ℓ = z := IsAlgClosed.exists_pow_nat_eq z hℓ.pos
  choose root hroot using hroot
  let b : ℕ → Ω := fun n => root^[n] a
  have hbs (n : ℕ) : b (n + 1) ^ ℓ = b n := by
    change (root^[n + 1] a) ^ ℓ = _
    rw [Function.iterate_succ_apply', hroot]
  have hb (n : ℕ) : b n ^ ℓ ^ n = a := by
    induction n with
    | zero => simp [b]
    | succ n ih => rw [pow_succ', pow_mul, hbs, ih]
  let B : IntermediateField R Ω := ⨆ n : ℕ, R⟮b n⟯
  have hmono : Monotone fun n : ℕ => R⟮b n⟯ := by
    refine monotone_nat_of_le_succ fun n => adjoin_simple_le_iff.mpr ?_
    rw [← hbs n]
    exact pow_mem (mem_adjoin_simple_self R _) ℓ
  have hpdvd (n : ℕ) (hn : 0 < n) : ¬ p ∣ p ^ n - 1 := by
    intro h
    have h1 : p ∣ p ^ n := dvd_pow_self p hn.ne'
    have h2 := (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hpp.pos) h1).mp h
    exact hpp.one_lt.ne' (Nat.dvd_one.mp h2)
  have hxB : x ∈ B := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup B, mem_fixedField_iff]
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    let σ' : Ω ≃ₐ[F] Ω := (σ.restrictScalars M).restrictScalars F
    have hσM : σ' ∈ M.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      fun m hm => σ.commutes ⟨m, R.algebraMap_mem ⟨m, hm⟩⟩
    refine hx σ' hσM fun c hc => ?_
    refine apply_eq_of_tame W hp hℓp σ' (hM σ' hσM) (fun c hc hcW => ?_) (hpro σ' hσM) ha0 haalg
      hval hb (fun n => hσ _ ((le_iSup (fun n : ℕ => R⟮b n⟯) n) (mem_adjoin_simple_self R _))) hc
    obtain ⟨n, hn, hcn⟩ := hres c hc hcW
    obtain ⟨z, hz, hcz⟩ := exists_pow_eq_self_sub_mem W (Nat.one_lt_pow hn.ne' hpp.one_lt) hcn
    have hzR : z ∈ R := by
      rcases eq_or_ne z 0 with rfl | hz0
      · exact zero_mem R
      · refine hmemR.mpr ⟨⟨p ^ n - 1, Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' hpp.one_lt),
          hpdvd n hn⟩, hmem _ ?_⟩
        refine mul_right_cancel₀ hz0 ?_
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hpp.pos), hz, one_mul]
    have hσz : σ' z = z := σ.commutes ⟨z, hzR⟩
    have h1 : σ' (c - z) ∈ W.nonunits :=
      smul_mem_nonunits (G := M.fixingSubgroup) W (fun σ x hx => hM σ σ.2 x hx) ⟨σ', hσM⟩ hcz
    have h2 := sub_mem h1 hcz
    rwa [map_sub, hσz, sub_sub_sub_cancel_right] at h2
  obtain ⟨n, hn⟩ : ∃ n, x ∈ R⟮b n⟯ := by
    rwa [← SetLike.mem_coe, coe_iSup_of_directed hmono.directed_le, Set.mem_iUnion] at hxB
  obtain ⟨f, hfR, hxf⟩ := exists_sub_mem_of_mem_adjoin W R hℓ haR' haR ha0 (hb n) hn hxW
  -- `τ` fixes `R`
  have hτM (m : M) : τ m = m := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ m m.2
  let τ' : Ω ≃ₐ[M] Ω := { τ with commutes' := hτM }
  have hτζ (n : I) : τ (ζ n) = ζ n := by
    have hv := valuation_eq_one_of_pow_eq_one W n.2.1 (hζ n).pow_eq_one
    have h0 : ζ n ≠ 0 := (hζ n).ne_zero n.2.1.ne'
    have halg : IsAlgebraic k (ζ n) :=
      IsAlgebraic.of_pow n.2.1 (by rw [(hζ n).pow_eq_one]; exact isAlgebraic_one)
    have h1 := hτres _ halg ((W.valuation_le_one_iff _).mp hv.le)
    refine (div_eq_one_iff_eq h0).mp (eq_one_of_pow_eq_one W
      (valuation_natCast_eq_one W hp n.2.2) ?_ ?_)
    · rw [div_pow, ← map_pow, (hζ n).pow_eq_one, map_one, div_one]
    · rw [W.mem_nonunits_iff] at h1 ⊢
      rwa [div_sub_one h0, map_div₀, hv, div_one]
  have hτf : τ f = f := by
    obtain ⟨n, hn⟩ := hmemR.mp hfR
    have h1 : M⟮ζ n⟯ ≤ fixedField (Subgroup.zpowers τ') := by
      refine adjoin_simple_le_iff.mpr ((mem_fixedField_iff _ _).mpr fun g hg => ?_)
      have h2 : τ' ∈ MulAction.stabilizer (Ω ≃ₐ[M] Ω) (ζ n) := hτζ n
      exact (Subgroup.zpowers_le.mpr h2) hg
    exact (mem_fixedField_iff _ _).mp (h1 hn) τ' (Subgroup.mem_zpowers τ')
  have h1 : τ (x - f) ∈ W.nonunits :=
    smul_mem_nonunits (G := M.fixingSubgroup) W (fun σ x hx => hM σ σ.2 x hx) ⟨τ, hτ⟩ hxf
  have h2 := sub_mem h1 hxf
  rwa [map_sub, hτf, sub_sub_sub_cancel_right] at h2

end Tame

end SectionConjecture.Standard.TameDecomposition
