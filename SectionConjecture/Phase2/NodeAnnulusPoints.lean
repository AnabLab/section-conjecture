import SectionConjecture.Phase2.NodeAnnulus

/-!
# Points of a node annulus and approximation by Laurent polynomials

With the notation of `SectionConjecture.Phase2.NodeAnnulus`: Gauss points exist on each of the
`ℓ` annuli of the cyclic cover `z ^ ℓ = t (t - 1) / (t - α)`, for every centre and radius in the
annulus `|α| < |t| < 1`, since the Galois group of the cover permutes these annuli. A function of
the cyclic cover bounded on a closed subannulus is there a uniform limit of Laurent polynomials.
This file constructs the Gauss points and proves the polynomial maximum principle used in
the identification of the inverse image of the annulus with `ℓ` copies of it in §5 of
*The p-adic section conjecture* (6 October 2026), proof of `prop:arbitrary-roots`, lines 111–116.
-/

namespace SectionConjecture.Phase2

open Polynomial
open scoped IntermediateField Pointwise

namespace NodeAnnulus

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The cyclic cover `z ^ ℓ = t (t - 1) / (t - α)` over a field `K` with the rank-one valuation
of `W`, where `|α| < 1` and `ℓ` is a prime that is a unit for the valuation, and a root `η` of
`η ^ ℓ = -1`, which numbers the annuli over `|α| < |t| < 1`. -/
structure IsCyclicCover (W : ValuationSubring L) (t z : L) (α η : K) (ℓ : ℕ) : Prop where
  isCoatom : IsCoatom W
  trdeg_eq_one : Algebra.trdeg K L = 1
  transcendental : Transcendental K t
  prime : ℓ.Prime
  odd : Odd ℓ
  valuation_prime : W.valuation (ℓ : L) = 1
  ne_zero : α ≠ 0
  lt_one : W.valuation (algebraMap K L α) < 1
  pow_eq : z ^ ℓ = t * (t - 1) / (t - algebraMap K L α)
  root : η ^ ℓ = -1

/-- The rank-one points of the annulus `|α| < |t| < 1`, `|z - η| < 1` of the cyclic cover. -/
def annulus (W : ValuationSubring L) (t z : L) (α η : K) : Set (ValuationSubring L) :=
  {V | IsCoatom V ∧ SameConst K W V ∧ V.valuation (algebraMap K L α) < V.valuation t ∧
    V.valuation t < 1 ∧ V.valuation (z - algebraMap K L η) < 1}

/-- The rank-one points of the closed subannulus `|ρ₂| ≤ |t| ≤ |ρ₁|`. -/
def closedAnnulus (W : ValuationSubring L) (t z : L) (α η ρ₁ ρ₂ : K) :
    Set (ValuationSubring L) :=
  {V | V ∈ annulus W t z α η ∧ V.valuation (algebraMap K L ρ₂) ≤ V.valuation t ∧
    V.valuation t ≤ V.valuation (algebraMap K L ρ₁)}

/-- Every point of a closed node annulus induces the prescribed valuation on the constants. -/
theorem sameConst_of_mem {W : ValuationSubring L} {t z : L} {α η ρ₁ ρ₂ : K} :
    ∀ V ∈ closedAnnulus W t z α η ρ₁ ρ₂, SameConst K W V := fun _ hV ↦ hV.1.2.1

/-- A Gauss point of any nonzero constant radius around any constant center prolongs with
rank one to the algebraic extension of the rational function field, as used in §5,
`prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem exists_gauss_point [IsAlgClosed K] {W : ValuationSubring L} (hr : IsCoatom W)
    (htr : Algebra.trdeg K L = 1) {t : L} (ht : Transcendental K t) {π : K} (hπ0 : π ≠ 0)
    (hπ : W.valuation (algebraMap K L π) < 1) (β : K) {r : K} (hr0 : r ≠ 0) :
    ∃ V : ValuationSubring L, IsCoatom V ∧ SameConst K W V ∧
      V.valuation (t - algebraMap K L β) = V.valuation (algebraMap K L r) ∧
      ∀ (P : K[X]) (i : ℕ), V.valuation (algebraMap K L ((P.comp (C r * X + C β)).coeff i)) ≤
        V.valuation (aeval t P) := by
  have hr' : algebraMap K L r ≠ 0 := (_root_.map_ne_zero _).mpr hr0
  let s : L := (t - algebraMap K L β) / algebraMap K L r
  have hts : algebraMap K L r * s + algebraMap K L β = t := by
    simp only [s]
    field_simp
    ring
  have hs : Transcendental K s := fun h ↦ ht (by
    rw [← hts]
    exact ((isAlgebraic_algebraMap r).mul h).add (isAlgebraic_algebraMap β))
  obtain ⟨V, hVc, hVs, hG⟩ := Standard.exists_valuationSubring_gauss (W.comap (algebraMap K L)) hs
  have hP (P : K[X]) : aeval s (P.comp (C r * X + C β)) = aeval t P := by
    rw [aeval_comp]
    congr 2
    simp [hts]
  have hb : IsTranscendenceBasis K (fun _ : Unit ↦ s) :=
    (algebraicIndependent_unique_type_iff.mpr hs).isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by rw [htr]; simp)
  have halg := hb.isAlgebraic
  rw [Set.range_const] at halg
  have hπW : (algebraMap K L π)⁻¹ ∉ W := by
    rw [← W.valuation_le_one_iff, map_inv₀, not_le]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).mpr ((_root_.map_ne_zero _).mpr hπ0))).mpr hπ
  refine ⟨V, isCoatom_of_gauss hr hπW hVc ((V.valuation_le_one_iff _).mp hVs.le) (fun c hc ↦ ?_)
    halg, hVc, ?_, fun P i ↦ ?_⟩
  · obtain ⟨i, hi, hmax⟩ := hG (X - C c)
    have h1 := hmax 1
    rw [← hi] at h1
    simp only [coeff_sub, coeff_X_one, coeff_C_succ, sub_zero, map_one, map_sub, aeval_X,
      aeval_C] at h1
    exact not_lt.mpr h1 hc
  · rw [← hts, add_sub_cancel_right, map_mul, hVs, mul_one]
  · obtain ⟨j, hj, hmax⟩ := hG (P.comp (C r * X + C β))
    rw [hP] at hj
    rw [hj]
    exact hmax i

/-- A polynomial bounded at a Gauss point is bounded throughout its disk, for valuations
agreeing on constants; this is used for node annuli in §5, `prop:arbitrary-roots`, of
*The p-adic section conjecture* (6 October 2026). -/
theorem valuation_aeval_le_of_gauss {W V V' : ValuationSubring L} (hV : SameConst K W V)
    (hV' : SameConst K W V') {t : L} {β r : K} (hr0 : r ≠ 0)
    (htV : V.valuation (t - algebraMap K L β) ≤ V.valuation (algebraMap K L r))
    (hG : ∀ (P : K[X]) (i : ℕ), V'.valuation (algebraMap K L ((P.comp (C r * X + C β)).coeff i)) ≤
        V'.valuation (aeval t P)) {P : K[X]} {c : K}
    (h : V'.valuation (aeval t P) ≤ V'.valuation (algebraMap K L c)) :
    V.valuation (aeval t P) ≤ V.valuation (algebraMap K L c) := by
  have hr' : algebraMap K L r ≠ 0 := (_root_.map_ne_zero _).mpr hr0
  let s : L := (t - algebraMap K L β) / algebraMap K L r
  have hts : algebraMap K L r * s + algebraMap K L β = t := by
    simp only [s]
    field_simp
    ring
  have hP : aeval s (P.comp (C r * X + C β)) = aeval t P := by
    rw [aeval_comp]
    congr 2
    simp [hts]
  have hs : V.valuation s ≤ 1 := by
    simp only [s]
    rw [map_div₀]
    exact (div_le_one₀ ((Valuation.pos_iff _).mpr hr')).mpr htV
  rw [← hP, aeval_eq_sum_range]
  refine V.valuation.map_sum_le fun i _ ↦ ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hs)).trans ?_
  apply (hV.isEquiv.le_iff_le (x := (P.comp (C r * X + C β)).coeff i) (y := c)).mpr
  exact hV'.isEquiv.le_iff_le.mp ((hG P i).trans h)

namespace IsCyclicCover

variable {W : ValuationSubring L} {t z : L} {α η : K} {ℓ : ℕ}

/-- The transcendental coordinate of a cyclic cover differs from every constant. -/
theorem t_ne (D : IsCyclicCover W t z α η ℓ) (c : K) : t - algebraMap K L c ≠ 0 :=
  fun h ↦ D.transcendental (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)

/-- The constant labeling a node annulus is nonzero, since its power is minus one. -/
theorem root_ne_zero (D : IsCyclicCover W t z α η ℓ) : η ≠ 0 := fun h ↦ by
  have := D.root
  rw [h, zero_pow D.prime.ne_zero] at this
  exact one_ne_zero (neg_eq_zero.mp this.symm)

/-- Every root of minus one has value one for every valuation of the covering field. -/
theorem valuation_root (D : IsCyclicCover W t z α η ℓ) (V : ValuationSubring L) {ξ : K}
    (hξ : ξ ^ ℓ = -1) : V.valuation (algebraMap K L ξ) = 1 := by
  have h : V.valuation (algebraMap K L ξ) ^ ℓ = 1 := by
    rw [← map_pow, ← map_pow, hξ, map_neg, V.valuation.map_neg, map_one, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le D.prime.ne_zero).mp h

/-- The cyclic-cover equation is `z ^ ℓ = -(1 - t) / (1 - α/t)` near the node, as in §5,
`prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem pow_eq' (D : IsCyclicCover W t z α η ℓ) :
    z ^ ℓ = -((1 - t) * (1 + -(algebraMap K L α / t))⁻¹) := by
  have h0 := D.transcendental.ne_zero
  have h1 := D.t_ne α
  have h2 : 1 + -(algebraMap K L α / t) = (t - algebraMap K L α) / t := by field_simp; ring
  rw [D.pow_eq, h2, inv_div]
  field_simp
  ring

/-- On the cyclic cover, `z ^ ℓ + 1 = (t - α/t) / (1 - α/t)`; this expresses its smallness
near the node in §5, `prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem pow_add_one (D : IsCyclicCover W t z α η ℓ) :
    z ^ ℓ + 1 = (t - algebraMap K L α / t) * (1 + -(algebraMap K L α / t))⁻¹ := by
  have h0 := D.transcendental.ne_zero
  have h1 := D.t_ne α
  have h2 : 1 + -(algebraMap K L α / t) = (t - algebraMap K L α) / t := by field_simp; ring
  rw [D.pow_eq, h2, inv_div]
  field_simp
  ring

/-- On the annulus `|α| < |t|`, the inverse coordinate `α/t` has value less than one. -/
theorem valuation_div_lt_one (D : IsCyclicCover W t z α η ℓ) {V : ValuationSubring L}
    (h : V.valuation (algebraMap K L α) < V.valuation t) :
    V.valuation (algebraMap K L α / t) < 1 := by
  rw [map_div₀]
  exact (div_lt_one₀ ((Valuation.pos_iff _).mpr D.transcendental.ne_zero)).mpr h

/-- On the annulus `|α| < |t|`, the denominator `1 - α/t` has value one. -/
theorem valuation_one_add (D : IsCyclicCover W t z α η ℓ) {V : ValuationSubring L}
    (h : V.valuation (algebraMap K L α) < V.valuation t) :
    V.valuation (1 + -(algebraMap K L α / t)) = 1 := by
  simpa only [sub_eq_add_neg] using
    V.valuation.map_one_sub_of_lt (D.valuation_div_lt_one h)

/-- On a node annulus, `|z ^ ℓ + 1| ≤ max (|t|, |α/t|)`, as in §5,
`prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem valuation_pow_add_one_le (D : IsCyclicCover W t z α η ℓ) {V : ValuationSubring L}
    (h : V.valuation (algebraMap K L α) < V.valuation t) :
    V.valuation (z ^ ℓ + 1) ≤ max (V.valuation t) (V.valuation (algebraMap K L α / t)) := by
  rw [D.pow_add_one, map_mul, map_inv₀, D.valuation_one_add h, inv_one, mul_one]
  exact V.valuation.map_sub _ _

/-- Every point over `|α| < |t| < 1` has `z` close to a root of minus one, so lies on one
node annulus, as in §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*
(6 October 2026). -/
theorem exists_root_near [IsAlgClosed K] (D : IsCyclicCover W t z α η ℓ)
    {V : ValuationSubring L} (h : V.valuation (algebraMap K L α) < V.valuation t)
    (h1 : V.valuation t < 1) :
    ∃ ξ : K, ξ ^ ℓ = -1 ∧ V.valuation (z - algebraMap K L ξ) < 1 := by
  by_contra! hn
  let P : K[X] := X ^ ℓ + C 1
  have hPm : P.Monic := monic_X_pow_add_C 1 D.prime.ne_zero
  have hroot (ξ) (hξ : ξ ∈ P.roots) : ξ ^ ℓ = -1 := by
    have := (mem_roots hPm.ne_zero).mp hξ
    simpa [P, IsRoot, eq_neg_iff_add_eq_zero] using this
  have hP : aeval z P = z ^ ℓ + 1 := by simp [P]
  have hprod : P = (P.roots.map fun ξ ↦ X - C ξ).prod := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots, hPm.leadingCoeff, map_one, one_mul]
  have hge (s : Multiset K) (hs : ∀ ξ ∈ s, 1 ≤ V.valuation (z - algebraMap K L ξ)) :
      1 ≤ V.valuation (aeval z (s.map fun ξ ↦ X - C ξ).prod) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul]
      refine one_le_mul (by simpa using hs a (by simp)) (ih fun ξ hξ ↦ hs ξ (by simp [hξ]))
  have h2 := hge P.roots fun ξ hξ ↦ hn ξ (hroot ξ hξ)
  rw [← hprod, hP] at h2
  exact h2.not_gt ((D.valuation_pow_add_one_le h).trans_lt
    (max_lt h1 (D.valuation_div_lt_one h)))

/-- The Kummer function `t (t - 1) / (t - α)` is not an `ℓ`-th power in `K(t)`, since its order at
zero is one. This proves connectedness of the cyclic cover in §5, `prop:arbitrary-roots`, of
*The p-adic section conjecture* (6 October 2026). -/
theorem not_pow (D : IsCyclicCover W t z α η ℓ) (b : K⟮t⟯) :
    (b : L) ^ ℓ ≠ t * (t - 1) / (t - algebraMap K L α) := by
  intro hb
  obtain ⟨f, g, hfg⟩ := IntermediateField.mem_adjoin_simple_iff K (b : L) |>.mp b.2
  have hinj : Function.Injective (aeval t : K[X] →ₐ[K] L) :=
    transcendental_iff_injective.mp D.transcendental
  have hg : g ≠ 0 := by
    rintro rfl
    rw [hfg] at hb
    simp only [map_zero, div_zero, zero_pow D.prime.ne_zero] at hb
    have h1 : t - 1 ≠ 0 := by simpa using D.t_ne 1
    exact div_ne_zero (mul_ne_zero D.transcendental.ne_zero h1) (D.t_ne α) hb.symm
  have hg' : aeval t g ≠ 0 := by rwa [Ne, map_eq_zero_iff _ hinj]
  have key : f ^ ℓ * (X - C α) = g ^ ℓ * (X * (X - C 1)) := by
    apply hinj
    rw [hfg, div_pow] at hb
    have := D.t_ne α
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_one]
    field_simp at hb
    linear_combination hb
  have hX1 : (X - C (1 : K) : K[X]) ≠ 0 := X_sub_C_ne_zero 1
  have hXα : (X - C α : K[X]) ≠ 0 := X_sub_C_ne_zero α
  have hR : g ^ ℓ * (X * (X - C 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hg) (mul_ne_zero X_ne_zero hX1)
  classical
  have hr := congrArg (rootMultiplicity 0) key
  rw [rootMultiplicity_mul (key ▸ hR), rootMultiplicity_mul hR,
    rootMultiplicity_mul (mul_ne_zero X_ne_zero hX1), rootMultiplicity_eq_zero (p := X - C α)
      (by simpa [IsRoot] using D.ne_zero), rootMultiplicity_eq_zero (p := X - C (1 : K))
      (by simp [IsRoot]), show (X : K[X]) = X - C 0 by simp, rootMultiplicity_X_sub_C_self,
    ← count_roots, ← count_roots, roots_pow, roots_pow, Multiset.count_nsmul,
    Multiset.count_nsmul] at hr
  have h2 : ℓ ∣ 1 := (Nat.dvd_add_right (Dvd.intro _ rfl : ℓ ∣ ℓ * g.roots.count 0)).mp
    ⟨f.roots.count 0, by simpa using hr.symm⟩
  exact D.prime.one_lt.ne' (Nat.dvd_one.mp h2)

/-- Every `ℓ`-th root of unity acts on the cyclic cover by multiplication on `z`, and this action
extends to the algebraic closure, as used to permute the node annuli in §5,
`prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem exists_algEquiv [IsAlgClosed L] [Algebra.IsAlgebraic K⟮t⟯ L] [CharZero L]
    (D : IsCyclicCover W t z α η ℓ) {ζ : K} (hζ : ζ ^ ℓ = 1) :
    ∃ σ : Gal(L/K⟮t⟯), σ z = algebraMap K L ζ * z := by
  have : IsAlgClosure K⟮t⟯ L := ⟨inferInstance, inferInstance⟩
  have : Normal K⟮t⟯ L := IsAlgClosure.normal K⟮t⟯ L
  have htK : t ∈ K⟮t⟯ := IntermediateField.mem_adjoin_simple_self K t
  let φ : K⟮t⟯ := ⟨t * (t - 1) / (t - algebraMap K L α), div_mem (mul_mem htK
    (sub_mem htK (one_mem _))) (sub_mem htK (IntermediateField.algebraMap_mem _ α))⟩
  have hirr : Irreducible (X ^ ℓ - C φ : K⟮t⟯[X]) := X_pow_sub_C_irreducible_of_prime D.prime
    fun b hb ↦ D.not_pow b (by simpa [φ] using congrArg (Subtype.val) hb)
  have hmon : (X ^ ℓ - C φ : K⟮t⟯[X]).Monic := monic_X_pow_sub_C φ D.prime.ne_zero
  have hz : z ^ ℓ = algebraMap K⟮t⟯ L φ := D.pow_eq
  have h1 := minpoly.eq_of_irreducible_of_monic hirr (x := z) (by simp [hz]) hmon
  have h2 := minpoly.eq_of_irreducible_of_monic hirr (x := algebraMap K L ζ * z)
    (by rw [map_sub, aeval_C, map_pow, aeval_X, mul_pow, hz, ← map_pow, hζ, map_one, one_mul,
      sub_self]) hmon
  exact isConjRoot_iff_exists_algEquiv.mp (h2.symm.trans h1 : IsConjRoot K⟮t⟯ _ z)

/-- **Gauss points on every annulus** of the cyclic cover: the Galois group permutes the
annuli, as in §5, `prop:arbitrary-roots`, of
*The p-adic section conjecture* (6 October 2026). -/
theorem exists_gauss_point [IsAlgClosed K] [IsAlgClosed L] [Algebra.IsAlgebraic K⟮t⟯ L]
    [CharZero L] (D : IsCyclicCover W t z α η ℓ) (β : K) {r : K} (hr0 : r ≠ 0)
    (h : ∀ V : ValuationSubring L, SameConst K W V →
      V.valuation (t - algebraMap K L β) = V.valuation (algebraMap K L r) →
      V.valuation (algebraMap K L α) < V.valuation t ∧ V.valuation t < 1) :
    ∃ V ∈ annulus W t z α η,
      V.valuation (t - algebraMap K L β) = V.valuation (algebraMap K L r) ∧
      ∀ (P : K[X]) (i : ℕ), V.valuation (algebraMap K L ((P.comp (C r * X + C β)).coeff i)) ≤
        V.valuation (aeval t P) := by
  obtain ⟨V, hV, hVc, hVt, hG⟩ := NodeAnnulus.exists_gauss_point D.isCoatom D.trdeg_eq_one
    D.transcendental D.ne_zero D.lt_one β hr0
  obtain ⟨h1, h2⟩ := h V hVc hVt
  obtain ⟨ξ, hξ, hz⟩ := D.exists_root_near h1 h2
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    rw [zero_pow D.prime.ne_zero] at hξ
    exact one_ne_zero (neg_eq_zero.mp hξ.symm)
  obtain ⟨σ, hσ⟩ := D.exists_algEquiv (ζ := η / ξ) (by
    rw [div_pow, hξ, D.root, div_self (neg_ne_zero.mpr one_ne_zero)])
  -- `σ⁻¹` moves `V` to the annulus of `η`
  have hfix (x : L) (hx : x ∈ K⟮t⟯) : (σ⁻¹)⁻¹ • x = x := by
    rw [inv_inv]; exact σ.commutes ⟨x, hx⟩
  have hle (x y : L) (hx : x ∈ K⟮t⟯) (hy : y ∈ K⟮t⟯) : (σ⁻¹ • V).valuation x ≤
      (σ⁻¹ • V).valuation y ↔ V.valuation x ≤ V.valuation y := by
    rw [smul_valuation_le_iff, hfix x hx, hfix y hy]
  have hC (c : K) : algebraMap K L c ∈ K⟮t⟯ := IntermediateField.algebraMap_mem _ c
  have htK : t ∈ K⟮t⟯ := IntermediateField.mem_adjoin_simple_self K t
  have hP (P : K[X]) : aeval t P ∈ K⟮t⟯ :=
    IntermediateField.algebra_adjoin_le_adjoin K _ (aeval_mem_adjoin_singleton K t)
  refine ⟨σ⁻¹ • V, ⟨isCoatom_smul hV _, fun c ↦ ?_, ?_, ?_, ?_⟩, ?_, fun P i ↦ ?_⟩
  · rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hfix _ (hC c)]
    exact hVc c
  · rw [← not_le, hle _ _ htK (hC α), not_le]
    exact h1
  · rw [← map_one (σ⁻¹ • V).valuation, ← not_le, hle _ _ (one_mem _) htK, not_le, map_one]
    exact h2
  · rw [← map_one (σ⁻¹ • V).valuation, ← not_le, smul_valuation_le_iff, not_le, inv_inv]
    have hσ1 : σ • (z - algebraMap K L η) =
        algebraMap K L (η / ξ) * (z - algebraMap K L ξ) := by
      rw [AlgEquiv.smul_def, map_sub, hσ, mul_sub, ← map_mul, div_mul_cancel₀ _ hξ0]
      congr 1
      exact σ.commutes ⟨_, hC η⟩
    rw [hσ1, AlgEquiv.smul_def, map_one, map_mul, map_div₀, map_div₀, D.valuation_root V D.root,
      D.valuation_root V hξ, div_one, one_mul, map_one]
    exact hz
  · exact le_antisymm ((hle _ _ (sub_mem htK (hC β)) (hC r)).mpr hVt.le)
      ((hle _ _ (hC r) (sub_mem htK (hC β))).mpr hVt.ge)
  · rw [hle _ _ (hC _) (hP P)]
    exact hG P i

end IsCyclicCover

end NodeAnnulus

end SectionConjecture.Phase2
