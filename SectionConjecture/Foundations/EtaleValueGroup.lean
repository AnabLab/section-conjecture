import Mathlib.Algebra.Polynomial.Identities
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The value group of an étale extension of a valuation ring

Let `L / K` be a finite extension of fields, `N / K` a Galois extension, `ι : L → N` a
`K`-embedding, and `V` a valuation subring of `N` with valuation `v`. Let `A → V ∩ K` be a ring
homomorphism, and suppose that `L = K(θ)`, where `θ` is a root of a monic `f ∈ A[X]` and
`v(ι f'(θ)) = 1`. We prove that `v(ι y) ∈ v(Kˣ)` for every nonzero `y ∈ L`
(`exists_valuation_algebraMap_eq`): the valuation rings `V ∩ K ⊂ V ∩ ι(L)` have the same value
group. Nothing is assumed on the rank of `V` or on the residue degree. This is the main step for
Stacks, Tag 0ASJ; see `Standard/EtaleLocalization.lean`.

**Proof.** It reads `v(ι y)` off the Newton polygon of a polynomial over `K`, without
henselizations or decomposition groups. In what follows `σ` runs over the `K`-embeddings `L → N`.

* All `σ(θ)` lie in `V`, since `θ` is integral over `A` (`mem_of_isIntegral`). We may assume that
  `v(ι θ) = 1`: otherwise replace `θ` by `θ + 1`. Put `δ = f'(θ) θ`. If `σ(δ)` and `τ(δ)` are units
  of `V` and `σ ≠ τ`, then `σ(θ) - τ(θ)` is a unit of `V` too (`isUnit_sub_of_isUnit_derivative`).
* For `k, l ≥ 0` put `z = y δ^k θ^l` and `P = ∏_σ (1 + σ(z) X)`. The coefficients of `P` lie in `K`
  (`exists_algebraMap_eq_coeff_prod`). We find `k` and `l` such that two neighbouring coefficients
  of `P` satisfy `v(P_{r+1}) = v(ι y) v(P_r) ≠ 0` (`exists_valuation_coeff_eq_mul`), and the theorem
  follows.
* Let `S` be the set of all `σ` such that `σ(δ)` is a unit of `V` and `v(σ y) = v(ι y)`. It
  contains `ι`. If `σ(δ)` is a unit, then `v(σ z) = v(σ y)`. If not, then for each `l` at most one
  `k` gives `v(σ z) = v(ι y)`. So we can choose `k` such that `v(σ z) ≠ v(ι y)` for all `σ ∉ S`
  and all `l < [L : K]`.
* The `σ(θ)` for `σ ∈ S` have distinct residues. So by Vandermonde there is an `l < #S` such that
  `∑_{σ ∈ S} σ(z) / ι(y)` is a unit of `V` (`exists_isUnit_sum_mul_pow`).
* Let `r` be the number of `σ` with `v(σ z) > v(ι y)`. Then the coefficients of `X^r` and `X^{r+1}`
  in `P(X / ι(y))` have the same nonzero value (`exists_valuation_coeff_eq`).
-/

open Polynomial IsLocalRing

namespace SectionConjecture.EtaleValueGroup

/-! ### A vertex of the Newton polygon -/

/-- The first two coefficients of `∏ (1 + a_i X)` are `1` and `∑ a_i`. -/
theorem coeff_prod_one_add_C_mul_X {R ι : Type*} [CommRing R] (s : Finset ι) (a : ι → R) :
    (∏ i ∈ s, (1 + C (a i) * X)).coeff 0 = 1 ∧
      (∏ i ∈ s, (1 + C (a i) * X)).coeff 1 = ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_coeff_zero, mul_coeff_one, ih.1, ih.2]
    simp [coeff_one, add_comm]

/-- **A horizontal edge of a Newton polygon.** Let `c_i` be finitely many elements of a field with
a valuation `v`, and `s` a set of indices such that `v(c_i) ≤ 1` for `i ∈ s`, `v(c_i) ≠ 1` for
`i ∉ s`, and `v(∑_{i ∈ s} c_i) = 1`. Then two neighbouring coefficients of `∏_i (1 + c_i X)` have
the same nonzero value.

Proof: divide the product by the product of the `c_i` with `v(c_i) > 1`, and let `r` be the number
of these. The quotient has coefficients in the valuation ring, and its reduction is
`X^r ∏ (1 + c̄_i X)`, over the `i` with `v(c_i) ≤ 1`. The coefficients of `X^r` and `X^{r+1}` in the
reduction are `1` and `∑_{i ∈ s} c̄_i ≠ 0`. -/
theorem exists_valuation_coeff_eq {N ι : Type*} [Field N] (V : ValuationSubring N) [Fintype ι]
    (c : ι → N) (s : Finset ι) (hs : ∀ i ∈ s, V.valuation (c i) ≤ 1)
    (hs' : ∀ i ∉ s, V.valuation (c i) ≠ 1) (hsum : V.valuation (∑ i ∈ s, c i) = 1) :
    ∃ r, (∏ i, (1 + C (c i) * X)).coeff r ≠ 0 ∧
      V.valuation ((∏ i, (1 + C (c i) * X)).coeff (r + 1)) =
        V.valuation ((∏ i, (1 + C (c i) * X)).coeff r) := by
  classical
  let p : ι → Prop := fun i ↦ V.valuation (c i) ≤ 1
  have hb : ∀ i, ∃ b : V, (b : N) = if p i then c i else (c i)⁻¹ := fun i ↦ by
    by_cases h : p i
    · exact ⟨⟨c i, (V.valuation_le_one_iff _).mp h⟩, by rw [ite_eq_left h]⟩
    · refine ⟨⟨(c i)⁻¹, (V.valuation_le_one_iff _).mp ?_⟩, by rw [ite_eq_right h]⟩
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (not_le.mp h).le
  choose b hb using hb
  set Q : V[X] := ∏ i, if p i then 1 + C (b i) * X else X + C (b i)
  set D : N := ∏ i, if p i then 1 else c i
  have hc0 : ∀ i, ¬ p i → c i ≠ 0 := fun i hi h0 ↦ hi (by simp [p, h0])
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
    split_ifs with h
    exacts [one_ne_zero, hc0 i h]
  have hP : ∏ i, (1 + C (c i) * X) = C D * Q.map (algebraMap V N) := by
    simp only [Q, D, Polynomial.map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hbi : algebraMap V N (b i) = if p i then c i else (c i)⁻¹ := hb i
    by_cases h : p i
    · rw [ite_eq_left h] at hbi
      simp [h, hbi]
    · rw [ite_eq_right h] at hbi
      simp only [h, ite_false, Polynomial.map_add, map_X, map_C, hbi, mul_add, ← C_mul,
        mul_inv_cancel₀ (hc0 i h), C_1]
      rw [add_comm]
  have hQ : Q.map (residue V) = (∏ i with p i, (1 + C (residue V (b i)) * X)) *
      X ^ (Finset.univ.filter (¬ p ·)).card := by
    have hterm : ∀ i, (if p i then 1 + C (b i) * X else X + C (b i)).map (residue V) =
        if p i then 1 + C (residue V (b i)) * X else X := fun i ↦ by
      by_cases h : p i
      · simp [h]
      · have h0 : residue V (b i) = 0 := by
          rw [residue_eq_zero_iff, V.valuation_lt_one_iff, hb i, ite_eq_right h, map_inv₀]
          exact inv_lt_one_of_one_lt₀ (not_le.mp h)
        simp [h, h0]
    rw [Polynomial.map_prod, Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_ite,
      Finset.prod_const]
  have hsum' : ∑ i with p i, residue V (b i) ≠ 0 := by
    have hsp : ∑ i with p i, residue V (b i) = ∑ i ∈ s, residue V (b i) := by
      refine (Finset.sum_subset (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs i hi⟩)
        fun i hi his ↦ ?_).symm
      have h : p i := (Finset.mem_filter.mp hi).2
      rw [residue_eq_zero_iff, V.valuation_lt_one_iff, hb i, ite_eq_left h]
      exact lt_of_le_of_ne h (hs' i his)
    rw [hsp, ← map_sum, Ne, residue_eq_zero_iff, V.valuation_lt_one_iff]
    have hcoe : ((∑ i ∈ s, b i : V) : N) = ∑ i ∈ s, c i := by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hb i, ite_eq_left (hs i hi)]
    rw [hcoe, hsum]
    exact lt_irrefl _
  set r := (Finset.univ.filter (¬ p ·)).card
  have hunit : ∀ j, residue V (Q.coeff j) ≠ 0 → V.valuation (algebraMap V N (Q.coeff j)) = 1 :=
    fun j hj ↦ (V.valuation_eq_one_iff _).mp ((residue_ne_zero_iff_isUnit _).mp hj)
  have h0 := hunit (0 + r) (by
    rw [← coeff_map, hQ, coeff_mul_X_pow, (coeff_prod_one_add_C_mul_X _ _).1]
    exact one_ne_zero)
  have h1 := hunit (1 + r) (by
    rw [← coeff_map, hQ, coeff_mul_X_pow, (coeff_prod_one_add_C_mul_X _ _).2]
    exact hsum')
  rw [zero_add] at h0
  rw [add_comm] at h1
  refine ⟨r, ?_, ?_⟩
  · rw [hP, coeff_C_mul, coeff_map]
    refine mul_ne_zero hD fun h ↦ ?_
    rw [h, map_zero] at h0
    exact zero_ne_one h0
  · rw [hP, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, map_mul, map_mul, h0, h1]

/-! ### Choice of the multiplier -/

/-- **Vandermonde over a local ring.** Let `t_i` and `a_i` be elements of a local ring, for `i` in
a finite set `s`, such that one of the `t_i` and all differences `a_i - a_j` for `i ≠ j` are units.
Then `∑_{i ∈ s} t_i a_i^l` is a unit for some `l < #s`: the residues of the `a_i` are distinct, so
their Vandermonde matrix is invertible. -/
theorem exists_isUnit_sum_mul_pow {O ι : Type*} [CommRing O] [IsLocalRing O] (s : Finset ι)
    (t a : ι → O) {i₀ : ι} (hi₀ : i₀ ∈ s) (ht : IsUnit (t i₀))
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (a i - a j)) :
    ∃ l < s.card, IsUnit (∑ i ∈ s, t i * a i ^ l) := by
  classical
  by_contra! h
  let e := s.equivFin
  have hinj : Function.Injective fun n : Fin s.card ↦ residue O (a (e.symm n)) := fun m n hmn ↦ by
    by_contra hne
    have hu := ha _ (e.symm m).2 _ (e.symm n).2 fun h ↦ hne (e.symm.injective (Subtype.ext h))
    rw [← residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero] at hu
    exact hu hmn
  have hzero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (v := fun n : Fin s.card ↦ residue O (t (e.symm n))) hinj fun l ↦ by
      have hl := h l l.2
      rw [← residue_ne_zero_iff_isUnit, not_not, map_sum] at hl
      simp only [map_mul, map_pow] at hl
      rw [← hl, ← Finset.sum_coe_sort s fun i ↦ residue O (t i) * residue O (a i) ^ (l : ℕ)]
      exact Equiv.sum_comp e.symm fun i : s ↦ residue O (t i) * residue O (a i) ^ (l : ℕ)
  have h1 := congrFun hzero (e ⟨i₀, hi₀⟩)
  simp only [Equiv.symm_apply_apply, Pi.zero_apply] at h1
  exact (residue_ne_zero_iff_isUnit _).mpr ht h1

/-- **The value of one element of a family, from a product over the family.** Let `V` be a
valuation subring of `N` with valuation `v`, and let `y_i ∈ N` and `a_i, d_i ∈ V` be finite
families. Suppose that `a_i` is a unit of `V` if `d_i` is one, and that `a_i - a_j` is a unit of `V`
if `d_i` and `d_j` are units and `i ≠ j`. Let `y_{i₀} ≠ 0`, and let `d_{i₀}` be a unit. Then there
are `k`, `l` and `r` such that the coefficients of `P = ∏_i (1 + y_i d_i^k a_i^l X)` satisfy
`P_r ≠ 0` and `v(P_{r+1}) = v(y_{i₀}) v(P_r)`.

The top of this file explains the choice of `k`, `l` and `r`, for the conjugates `y_i = σ(y)`,
`a_i = σ(θ)` and `d_i = σ(δ)`. -/
theorem exists_valuation_coeff_eq_mul {N ι : Type*} [Field N] (V : ValuationSubring N) [Fintype ι]
    (y : ι → N) (a d : ι → V) {i₀ : ι} (hy : y i₀ ≠ 0) (hd : IsUnit (d i₀))
    (had : ∀ i, IsUnit (d i) → IsUnit (a i))
    (ha : ∀ i j, IsUnit (d i) → IsUnit (d j) → i ≠ j → IsUnit (a i - a j)) :
    ∃ k l r : ℕ, (∏ i, (1 + C (y i * d i ^ k * a i ^ l) * X)).coeff r ≠ 0 ∧
      V.valuation ((∏ i, (1 + C (y i * d i ^ k * a i ^ l) * X)).coeff (r + 1)) =
        V.valuation (y i₀) *
          V.valuation ((∏ i, (1 + C (y i * d i ^ k * a i ^ l) * X)).coeff r) := by
  classical
  have hv0 : V.valuation (y i₀) ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  -- the exponents `k` for which some `i` with `d_i` not a unit gives the value of `y i₀`
  let bad : ι × Fin (Fintype.card ι) → Set ℕ := fun q ↦
    {k | V.valuation (y q.1 * d q.1 ^ k * a q.1 ^ (q.2 : ℕ)) = V.valuation (y i₀) ∧
      ¬ IsUnit (d q.1)}
  have hbad : ∀ q, (bad q).Subsingleton := by
    rintro q k ⟨hk, hdq⟩ k' ⟨hk', -⟩
    by_contra hne
    wlog hlt : k < k' generalizing k k'
    · exact this hk' hk (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hd1 : V.valuation (d q.1 : N) < 1 := (V.valuation_lt_one_iff _).mp hdq
    have hm : V.valuation (d q.1 : N) ^ (m + 1) < 1 := pow_lt_one₀ zero_le hd1 (Nat.succ_ne_zero m)
    refine hm.ne (mul_left_cancel₀ hv0 ?_)
    rw [mul_one]
    nth_rw 1 [← hk]
    rw [← hk', ← map_pow, ← map_mul]
    congr 1
    ring
  obtain ⟨k, hk⟩ := (Set.finite_iUnion fun q ↦ (hbad q).finite).exists_notMem
  simp only [Set.mem_iUnion, not_exists] at hk
  -- the `i` with `d_i` a unit and `y_i` of the same value as `y i₀`; there `y i = u i * y i₀`
  let s : Finset ι := {i | IsUnit (d i) ∧ V.valuation (y i) = V.valuation (y i₀)}
  have hi₀ : i₀ ∈ s := by simp [s, hd]
  have hu : ∀ i, ∃ u : V, i ∈ s → (u : N) = y i / y i₀ := fun i ↦ by
    by_cases hi : i ∈ s
    · refine ⟨⟨y i / y i₀, (V.valuation_le_one_iff _).mp ?_⟩, fun _ ↦ rfl⟩
      rw [map_div₀, (Finset.mem_filter.mp hi).2.2, div_self hv0]
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose u hu using hu
  obtain ⟨l, hl, hlu⟩ := exists_isUnit_sum_mul_pow s (fun i ↦ u i * d i ^ k) a hi₀
    (by
      have h1 : u i₀ = 1 := Subtype.ext (by rw [hu i₀ hi₀, div_self hy]; rfl)
      rw [h1, one_mul]
      exact hd.pow k)
    fun i hi j hj hij ↦ ha i j (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1 hij
  have hl' : l < Fintype.card ι := hl.trans_le s.card_le_univ
  -- apply the previous lemmas after dividing by `y i₀`
  have hcs : ∀ i ∈ s, y i * d i ^ k * a i ^ l / y i₀ = ((u i * d i ^ k * a i ^ l : V) : N) :=
    fun i hi ↦ by
      push_cast
      rw [hu i hi]
      ring
  obtain ⟨r, hr, hr'⟩ := exists_valuation_coeff_eq V (fun i ↦ y i * d i ^ k * a i ^ l / y i₀) s
    (fun i hi ↦ by
      rw [hcs i hi]
      exact V.valuation_le_one _)
    (fun i hi h ↦ by
      rw [map_div₀, div_eq_one_iff_eq hv0] at h
      by_cases hdi : IsUnit (d i)
      · refine hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi, ?_⟩)
        rwa [map_mul, map_mul, map_pow, map_pow, (V.valuation_eq_one_iff _).mp hdi,
          (V.valuation_eq_one_iff _).mp (had i hdi), one_pow, one_pow, mul_one, mul_one] at h
      · exact hk (i, ⟨l, hl'⟩) ⟨h, hdi⟩)
    (by
      rw [Finset.sum_congr rfl hcs, ← AddSubmonoidClass.coe_finsetSum]
      exact (V.valuation_eq_one_iff _).mp hlu)
  set P : N[X] := ∏ i, (1 + C (y i * d i ^ k * a i ^ l) * X)
  have hP : ∏ i, (1 + C (y i * d i ^ k * a i ^ l / y i₀) * X) = P.comp (C (y i₀)⁻¹ * X) := by
    rw [prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [div_eq_mul_inv, mul_assoc]
  rw [hP] at hr hr'
  simp only [comp_C_mul_X_coeff] at hr hr'
  refine ⟨k, l, r, left_ne_zero_of_mul hr, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_inv₀, pow_succ', ← mul_assoc] at hr'
  have h1 := mul_right_cancel₀ (pow_ne_zero r (inv_ne_zero hv0)) hr'
  rw [← h1, mul_left_comm, mul_inv_cancel₀ hv0, mul_one]

/-! ### Descent to the base field -/

/-- **A root with invertible derivative is far from the other roots.** If `a ≠ b` are roots of a
polynomial `F` over a domain and `F'(a)` is a unit, then `a - b` is a unit: for some `m` we have
`0 = F(b) - F(a) = (b - a) (F'(a) + m (b - a))`, so `a - b` divides `F'(a)`. -/
theorem isUnit_sub_of_isUnit_derivative {O : Type*} [CommRing O] [IsDomain O] {F : O[X]} {a b : O}
    (ha : F.eval a = 0) (hb : F.eval b = 0) (hab : a ≠ b) (h : IsUnit (F.derivative.eval a)) :
    IsUnit (a - b) := by
  obtain ⟨m, hm⟩ := F.binomExpansion a (b - a)
  rw [add_sub_cancel, hb, ha, zero_add] at hm
  have h0 : (b - a) * (F.derivative.eval a + m * (b - a)) = 0 := by linear_combination -hm
  have h1 := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hab.symm)
  exact isUnit_of_dvd_unit ⟨m, by linear_combination h1⟩ h

section Descent

variable {K L N : Type*} [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N]
  [FiniteDimensional K L] [IsGalois K N]

/-- **The coefficients of `∏_σ (1 + σ(z) X)` lie in `K`**, where `z ∈ L`, `σ` runs over the
`K`-embeddings `L → N`, and `N / K` is Galois: `Gal(N/K)` permutes the embeddings. -/
theorem exists_algebraMap_eq_coeff_prod (z : L) (j : ℕ) :
    ∃ b : K, algebraMap K N b = (∏ σ : L →ₐ[K] N, (1 + C (σ z) * X)).coeff j := by
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun τ ↦ ?_
  have h : (∏ σ : L →ₐ[K] N, (1 + C (σ z) * X)).map (τ : N →+* N) =
      ∏ σ : L →ₐ[K] N, (1 + C (σ z) * X) := by
    rw [Polynomial.map_prod]
    refine Fintype.prod_equiv (AlgEquiv.refl.arrowCongr τ) _ _ fun σ ↦ ?_
    simp
  conv_rhs => rw [← h, coeff_map]
  rfl

variable {A : Type*} [CommRing A] [Algebra A K] [Algebra A L] [IsScalarTower A K L]
  (V : ValuationSubring N) (hA : ∀ a : A, algebraMap K N (algebraMap A K a) ∈ V)

omit [FiniteDimensional K L] [IsGalois K N] in
include hA in
/-- If `x ∈ L` is integral over `A` and `V` is a valuation subring of `N` that contains the image of
`A`, then all conjugates `σ(x) ∈ N` of `x` lie in `V`. -/
theorem mem_of_isIntegral {x : L} (hx : IsIntegral A x) (σ : L →ₐ[K] N) : σ x ∈ V := by
  let j : A →+* V := ((algebraMap K N).comp (algebraMap A K)).codRestrict V.toSubring hA
  have hj : (algebraMap V N).comp j = (σ : L →+* N).comp (algebraMap A L) := RingHom.ext fun a ↦ by
    change algebraMap K N (algebraMap A K a) = σ (algebraMap A L a)
    rw [IsScalarTower.algebraMap_apply A K L, AlgHom.commutes]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.map_of_comp_eq j (σ : L →+* N) hj)
  exact (hb : (b : N) = σ x) ▸ b.2

include hA in
/-- The case of `exists_valuation_algebraMap_eq` in which the generator `θ` is a unit at `V`. The
hypothesis `hθ`, that `K`-embeddings `L → N` are determined by their values at `θ`, replaces
`L = K(θ)`. -/
theorem exists_valuation_algebraMap_eq_of_unit {f : A[X]} (hf : f.Monic) {θ : L}
    (hθ : Function.Injective fun σ : L →ₐ[K] N ↦ σ θ) (hfθ : aeval θ f = 0) (ι : L →ₐ[K] N)
    (hu : V.valuation (ι θ) = 1) (hder : V.valuation (ι (aeval θ (derivative f))) = 1)
    {y : L} (hy : y ≠ 0) : ∃ b : K, V.valuation (algebraMap K N b) = V.valuation (ι y) := by
  classical
  let j : A →+* V := ((algebraMap K N).comp (algebraMap A K)).codRestrict V.toSubring hA
  let a : (L →ₐ[K] N) → V := fun σ ↦ ⟨σ θ, mem_of_isIntegral V hA ⟨f, hf, hfθ⟩ σ⟩
  have ha : ∀ σ, algebraMap V N (a σ) = σ θ := fun _ ↦ rfl
  have hev : ∀ (p : A[X]) (σ : L →ₐ[K] N),
      algebraMap V N ((p.map j).eval (a σ)) = σ (aeval θ p) := fun p σ ↦ by
    rw [eval_map, hom_eval₂, ha, aeval_def, ← AlgHom.coe_toRingHom, hom_eval₂]
    congr 1
    ext c
    change algebraMap K N (algebraMap A K c) = σ (algebraMap A L c)
    rw [IsScalarTower.algebraMap_apply A K L, AlgHom.commutes]
  have ha0 : ∀ σ, (f.map j).eval (a σ) = 0 := fun σ ↦
    FaithfulSMul.algebraMap_injective V N (by rw [hev, hfθ, map_zero, map_zero])
  let d : (L →ₐ[K] N) → V := fun σ ↦ (derivative (f.map j)).eval (a σ) * a σ
  have hd : ∀ σ, algebraMap V N (d σ) = σ (aeval θ (derivative f) * θ) := fun σ ↦ by
    rw [map_mul, map_mul, ← hev, ha, derivative_map]
  obtain ⟨k, l, r, hr, hr'⟩ := exists_valuation_coeff_eq_mul V (fun σ : L →ₐ[K] N ↦ σ y) a d
    (i₀ := ι) ((map_ne_zero ι).mpr hy) (by
      rw [V.valuation_eq_one_iff]
      change V.valuation (algebraMap V N (d ι)) = 1
      rw [hd, map_mul, map_mul, hu, hder, one_mul])
    (fun σ h ↦ isUnit_of_mul_isUnit_right h)
    (fun σ τ hσ _ hne ↦ isUnit_sub_of_isUnit_derivative (ha0 σ) (ha0 τ)
      (fun h ↦ hne (hθ (congrArg Subtype.val h))) (isUnit_of_mul_isUnit_left hσ))
  have hz : ∀ σ : L →ₐ[K] N, σ y * d σ ^ k * a σ ^ l =
      σ (y * (aeval θ (derivative f) * θ) ^ k * θ ^ l) := fun σ ↦ by
    rw [map_mul σ, map_mul σ, map_pow, map_pow, ← hd]
    rfl
  simp only [hz] at hr hr'
  obtain ⟨b₀, hb₀⟩ := exists_algebraMap_eq_coeff_prod (K := K) (N := N)
    (y * (aeval θ (derivative f) * θ) ^ k * θ ^ l) r
  obtain ⟨b₁, hb₁⟩ := exists_algebraMap_eq_coeff_prod (K := K) (N := N)
    (y * (aeval θ (derivative f) * θ) ^ k * θ ^ l) (r + 1)
  rw [← hb₀] at hr hr'
  rw [← hb₁] at hr'
  refine ⟨b₁ / b₀, ?_⟩
  rw [map_div₀, map_div₀, hr', mul_div_cancel_right₀ _ ((Valuation.ne_zero_iff _).mpr hr)]

include hA in
/-- **The value group of an étale extension.** Let `L / K` be finite, `N / K` Galois, and `V` a
valuation subring of `N` that contains the image of `A`, with valuation `v`. Suppose that
`L = K(θ)`, where `θ` is a root of a monic `f ∈ A[X]`, and that `v(ι f'(θ)) = 1` for a
`K`-embedding `ι : L → N`. Then for every nonzero `y ∈ L` there is a `b ∈ K` with `v(b) = v(ι y)`.

The proof is described at the top of this file. -/
theorem exists_valuation_algebraMap_eq {f : A[X]} (hf : f.Monic) {θ : L}
    (hθ : IntermediateField.adjoin K {θ} = ⊤) (hfθ : aeval θ f = 0) (ι : L →ₐ[K] N)
    (hder : V.valuation (ι (aeval θ (derivative f))) = 1) {y : L} (hy : y ≠ 0) :
    ∃ b : K, V.valuation (algebraMap K N b) = V.valuation (ι y) := by
  have hθ' : Function.Injective fun σ : L →ₐ[K] N ↦ σ θ := fun σ τ h ↦ by
    have hst : σ.comp (⊤ : IntermediateField K L).val = τ.comp (⊤ : IntermediateField K L).val :=
      IntermediateField.algHom_ext_of_eq_adjoin K hθ.symm fun x hx ↦ by
        obtain rfl := Set.mem_singleton_iff.mp hx
        exact h
    exact AlgHom.ext fun x ↦ DFunLike.congr_fun hst ⟨x, IntermediateField.mem_top⟩
  -- `θ` or `θ + 1` is a unit at `V`; translate `θ` and `f`
  obtain ⟨c, hc⟩ : ∃ c : A, V.valuation (ι (θ + algebraMap A L c)) = 1 := by
    let t : V := ⟨ι θ, mem_of_isIntegral V hA ⟨f, hf, hfθ⟩ ι⟩
    rcases isUnit_or_isUnit_of_isUnit_add (a := t + 1) (b := -t) (by simp) with h | h
    · exact ⟨1, by simpa using (V.valuation_eq_one_iff _).mp h⟩
    · exact ⟨0, by simpa using (V.valuation_eq_one_iff _).mp h⟩
  have hcomp : ∀ p : A[X], aeval (θ + algebraMap A L c) (p.comp (X - C c)) = aeval θ p := fun p ↦ by
    simp [aeval_comp]
  refine exists_valuation_algebraMap_eq_of_unit V hA (hf.comp_X_sub_C c)
    (θ := θ + algebraMap A L c) (fun σ τ h ↦ hθ' ?_) (by rw [hcomp, hfθ]) ι hc ?_ hy
  · simp only [map_add, IsScalarTower.algebraMap_apply A K L, AlgHom.commutes] at h
    exact add_right_cancel h
  · rw [derivative_comp]
    simpa [hcomp] using hder

end Descent

end SectionConjecture.EtaleValueGroup
