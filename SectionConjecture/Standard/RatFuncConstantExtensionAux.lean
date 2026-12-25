import SectionConjecture.Curves.TauCetiPlaces
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# The inclusion `k(X) ⊆ K(X)` of rational function fields

For a field extension `K/k`, Mathlib's `RatFunc.liftAlgebra` makes `K(X)` a `k(X)`-algebra: the
inclusion maps `X` to `X` and a polynomial to its image under `k → K`. This file compares the
two fields, for use in `SectionConjecture.Standard.RatFuncConstantExtension`:

* `RatFuncConstantExtension.ord_infty_algebraMap_ratFunc` and
  `RatFuncConstantExtension.ord_adicOfIrreducible_X_sub_C_algebraMap_ratFunc`: the places `P_∞`
  and `P_{X-a}` of `K(X)` restrict to the places `P_∞` and `P_{X-a}` of `k(X)` with the same order
  function;
* `RatFuncConstantExtension.existsUnique_ord_algebraMap_ratFunc` and
  `RatFuncConstantExtension.ord_algebraMap_ratFunc_eq_zero_or_exists`: for algebraically closed
  `k`, every place of `k(X)` has exactly one place of `K(X)` above it, and every place of `K(X)`
  restricts to `k(X)` trivially or as a place with the same order function;
* `RatFuncConstantExtension.mem_range_algebraMap_ratFunc_of_isAlgebraic`: for algebraically
  closed `k`, `k(X)` is algebraically closed in `K(X)`;
* `RatFuncConstantExtension.exists_algEquiv_ratFunc`: if `T₀ ≅ k(t)`, `T ≅ K(t)` and `T` is
  generated over `K` by the image of `T₀`, then `T₀ → T` is isomorphic to `k(X) → K(X)`.

The places of `k(X)` are classified by `TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible`
(H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Thm. 1.2.2).
-/

noncomputable section

open Polynomial TauCeti.Place
open scoped RatFunc

attribute [local instance] Polynomial.algebra

namespace SectionConjecture.Standard.RatFuncConstantExtension

section RatFunc

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The inclusion `k(X) → K(X)` maps a polynomial to its image under `k → K`. -/
theorem algebraMap_ratFunc_algebraMap (p : k[X]) :
    algebraMap k⟮X⟯ K⟮X⟯ (algebraMap k[X] k⟮X⟯ p) =
      algebraMap K[X] K⟮X⟯ (p.map (algebraMap k K)) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k[X] K[X] K⟮X⟯]
  rfl

/-- The inclusion `k(X) → K(X)` maps `X` to `X`. -/
theorem algebraMap_ratFunc_X : algebraMap k⟮X⟯ K⟮X⟯ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, algebraMap_ratFunc_algebraMap, Polynomial.map_X,
    RatFunc.algebraMap_X]

/-- The inclusion `k(X) → K(X)` preserves the degree of rational functions. -/
theorem intDegree_algebraMap_ratFunc (x : k⟮X⟯) :
    (algebraMap k⟮X⟯ K⟮X⟯ x).intDegree = x.intDegree := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hmap (p : k[X]) (hp : p ≠ 0) : algebraMap K[X] K⟮X⟯ (p.map (algebraMap k K)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero ((Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr hp)
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [map_div₀, algebraMap_ratFunc_algebraMap, algebraMap_ratFunc_algebraMap,
    RatFunc.intDegree_div (hmap _ (RatFunc.num_ne_zero hx)) (hmap _ x.denom_ne_zero),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_map, natDegree_map,
    RatFunc.intDegree]

/-- The place `P_∞` of `K(X)` restricts to the place `P_∞` of `k(X)`, with the same order
function. -/
theorem ord_infty_algebraMap_ratFunc (x : k⟮X⟯) :
    (infty K).ord (algebraMap k⟮X⟯ K⟮X⟯ x) = (infty k).ord x := by
  rw [ord_infty, ord_infty, intDegree_algebraMap_ratFunc]

/-- The multiplicity of the root `a` does not change under `k → K`. -/
theorem multiplicity_map_X_sub_C (a : k) {p : k[X]} (hp : p ≠ 0) :
    multiplicity (X - C (algebraMap k K a)) (p.map (algebraMap k K)) =
      multiplicity (X - C a) p := by
  classical
  have h₁ := rootMultiplicity_eq_multiplicity p a
  have h₂ := rootMultiplicity_eq_multiplicity (p.map (algebraMap k K)) (algebraMap k K a)
  rw [ite_eq_right hp] at h₁
  rw [ite_eq_right ((Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr hp)] at h₂
  rw [← h₁, ← h₂, ← eq_rootMultiplicity_map (algebraMap k K).injective]

/-- The place `P_{X-a}` of `K(X)`, for `a ∈ k`, restricts to the place `P_{X-a}` of `k(X)`, with
the same order function. -/
theorem ord_adicOfIrreducible_X_sub_C_algebraMap_ratFunc (a : k) (x : k⟮X⟯) :
    (adicOfIrreducible (irreducible_X_sub_C (algebraMap k K a))).ord (algebraMap k⟮X⟯ K⟮X⟯ x) =
      (adicOfIrreducible (irreducible_X_sub_C a)).ord x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hmap (p : k[X]) (hp : p ≠ 0) : p.map (algebraMap k K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr hp
  have key (p : k[X]) (hp : p ≠ 0) :
      (adicOfIrreducible (irreducible_X_sub_C (algebraMap k K a))).ord
          (algebraMap K[X] K⟮X⟯ (p.map (algebraMap k K))) =
        (adicOfIrreducible (irreducible_X_sub_C a)).ord (algebraMap k[X] k⟮X⟯ p) := by
    rw [ord_adicOfIrreducible_algebraMap _ (hmap p hp), ord_adicOfIrreducible_algebraMap _ hp,
      multiplicity_map_X_sub_C a hp]
  conv_lhs => rw [← RatFunc.num_div_denom x]
  conv_rhs => rw [← RatFunc.num_div_denom x]
  rw [map_div₀, algebraMap_ratFunc_algebraMap, algebraMap_ratFunc_algebraMap,
    ord_div _ (RatFunc.algebraMap_ne_zero (hmap _ (RatFunc.num_ne_zero hx)))
      (RatFunc.algebraMap_ne_zero (hmap _ x.denom_ne_zero)),
    ord_div _ (RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hx))
      (RatFunc.algebraMap_ne_zero x.denom_ne_zero),
    key _ (RatFunc.num_ne_zero hx), key _ x.denom_ne_zero]

/-- Over an algebraically closed `k`, an irreducible polynomial over `K` that is not associated to
any `X - a` with `a ∈ k` divides no nonzero polynomial over `k`: those are products of a constant
and factors `X - a`. -/
theorem not_dvd_map_of_forall_not_associated [IsAlgClosed k] {q : K[X]} (hq : Irreducible q)
    (hqa : ∀ a : k, ¬Associated q (X - C (algebraMap k K a))) {p : k[X]} (hp : p ≠ 0) :
    ¬q ∣ p.map (algebraMap k K) := by
  intro hdvd
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p)),
    Polynomial.map_mul, map_C, Polynomial.map_multiset_prod, Multiset.map_map] at hdvd
  rcases hq.prime.dvd_or_dvd hdvd with h | h
  · exact hq.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr
      ((leadingCoeff_ne_zero.mpr hp).isUnit.map (algebraMap k K))))
  · obtain ⟨a, -, ha⟩ := hq.prime.exists_mem_multiset_map_dvd h
    refine hqa a (hq.associated_of_dvd (irreducible_X_sub_C _) ?_)
    simpa using ha

/-- Over an algebraically closed `k`, the place `P_q` of `K(X)` of an irreducible `q` that is not
associated to any `X - a` with `a ∈ k` restricts to the trivial valuation of `k(X)`. -/
theorem ord_adicOfIrreducible_algebraMap_ratFunc_eq_zero [IsAlgClosed k] {q : K[X]}
    (hq : Irreducible q) (hqa : ∀ a : k, ¬Associated q (X - C (algebraMap k K a))) {x : k⟮X⟯}
    (hx : x ≠ 0) : (adicOfIrreducible hq).ord (algebraMap k⟮X⟯ K⟮X⟯ x) = 0 := by
  have hmap (p : k[X]) (hp : p ≠ 0) : p.map (algebraMap k K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr hp
  have key (p : k[X]) (hp : p ≠ 0) :
      (adicOfIrreducible hq).ord (algebraMap K[X] K⟮X⟯ (p.map (algebraMap k K))) = 0 := by
    rw [ord_adicOfIrreducible_algebraMap hq (hmap p hp), Nat.cast_eq_zero]
    exact multiplicity_eq_zero_of_not_dvd (not_dvd_map_of_forall_not_associated hq hqa hp)
  rw [← RatFunc.num_div_denom x, map_div₀, algebraMap_ratFunc_algebraMap,
    algebraMap_ratFunc_algebraMap,
    ord_div _ (RatFunc.algebraMap_ne_zero (hmap _ (RatFunc.num_ne_zero hx)))
      (RatFunc.algebraMap_ne_zero (hmap _ x.denom_ne_zero)),
    key _ (RatFunc.num_ne_zero hx), key _ x.denom_ne_zero, sub_zero]

/-- Over an algebraically closed field `k`, every place of `k(X)` is `P_∞` or a `P_{X-a}`
(Stichtenoth, Thm. 1.2.2). -/
theorem eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C_of_isAlgClosed [IsAlgClosed k]
    (P : TauCeti.Place k k⟮X⟯) :
    P = infty k ∨ ∃ a : k, P = adicOfIrreducible (irreducible_X_sub_C a) := by
  rcases eq_infty_or_exists_eq_adicOfIrreducible P with h | ⟨q, hq, rfl⟩
  · exact .inl h
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root q (degree_pos_of_irreducible hq).ne'
  exact .inr ⟨a, (adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mpr
    ((irreducible_X_sub_C a).associated_of_dvd hq (dvd_iff_isRoot.mpr ha)).symm⟩

/-- A place of `K(X)` at which `X - b` has positive order is `P_{X-b}`. -/
theorem eq_adicOfIrreducible_X_sub_C_of_ord_pos {Q : TauCeti.Place K K⟮X⟯} (b : K)
    (h : 0 < Q.ord (algebraMap K[X] K⟮X⟯ (X - C b))) :
    Q = adicOfIrreducible (irreducible_X_sub_C b) := by
  classical
  rcases eq_infty_or_exists_eq_adicOfIrreducible Q with rfl | ⟨q, hq, rfl⟩
  · rw [ord_infty, RatFunc.intDegree_polynomial, natDegree_X_sub_C] at h
    norm_num at h
  · rw [ord_adicOfIrreducible_algebraMap_irreducible hq (irreducible_X_sub_C b)] at h
    split_ifs at h with hassoc
    · exact (adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mpr hassoc
    · exact absurd h (lt_irrefl 0)

/-- A place of `K(X)` at which `X` has negative order is `P_∞`. -/
theorem eq_infty_of_ord_X_neg {Q : TauCeti.Place K K⟮X⟯} (h : Q.ord RatFunc.X < 0) :
    Q = infty K := by
  refine exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨X, ?_⟩
  rw [mem_integers_iff_ord_nonneg, RatFunc.algebraMap_X, not_le]
  exact h

/-- **Places above a place of `k(X)`.** Over an algebraically closed field `k`, every place of
`k(X)/k` has exactly one place of `K(X)/K` above it, and it has the same order function: `P_∞`
above `P_∞` and `P_{X-a}` above `P_{X-a}` (Stichtenoth, Thm. 1.2.2). -/
theorem existsUnique_ord_algebraMap_ratFunc [IsAlgClosed k] (Q₀ : TauCeti.Place k k⟮X⟯) :
    ∃! Q : TauCeti.Place K K⟮X⟯, ∀ x : k⟮X⟯, Q.ord (algebraMap k⟮X⟯ K⟮X⟯ x) = Q₀.ord x := by
  rcases eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C_of_isAlgClosed Q₀ with rfl | ⟨a, rfl⟩
  · refine ⟨infty K, ord_infty_algebraMap_ratFunc, fun Q hQ ↦ eq_infty_of_ord_X_neg ?_⟩
    have h := hQ RatFunc.X
    rw [algebraMap_ratFunc_X, ord_infty, RatFunc.intDegree_X] at h
    rw [h]
    norm_num
  · refine ⟨adicOfIrreducible (irreducible_X_sub_C (algebraMap k K a)),
      ord_adicOfIrreducible_X_sub_C_algebraMap_ratFunc a,
      fun Q hQ ↦ eq_adicOfIrreducible_X_sub_C_of_ord_pos _ ?_⟩
    have h := hQ (algebraMap k[X] k⟮X⟯ (X - C a))
    rw [algebraMap_ratFunc_algebraMap, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] at h
    rw [h, ord_adicOfIrreducible_algebraMap_irreducible _ (irreducible_X_sub_C a),
      ite_eq_left (Associated.refl _)]
    exact one_pos

/-- **Restriction of a place of `K(X)`.** Over an algebraically closed field `k`, every place of
`K(X)/K` restricts to `k(X)` either trivially or as a place of `k(X)/k` with the same order
function (Stichtenoth, Thm. 1.2.2). -/
theorem ord_algebraMap_ratFunc_eq_zero_or_exists [IsAlgClosed k] (Q : TauCeti.Place K K⟮X⟯) :
    (∀ x : k⟮X⟯, x ≠ 0 → Q.ord (algebraMap k⟮X⟯ K⟮X⟯ x) = 0) ∨
      ∃ Q₀ : TauCeti.Place k k⟮X⟯, ∀ x : k⟮X⟯, Q.ord (algebraMap k⟮X⟯ K⟮X⟯ x) = Q₀.ord x := by
  rcases eq_infty_or_exists_eq_adicOfIrreducible Q with rfl | ⟨q, hq, rfl⟩
  · exact .inr ⟨infty k, ord_infty_algebraMap_ratFunc⟩
  by_cases h : ∃ a : k, Associated q (X - C (algebraMap k K a))
  · obtain ⟨a, ha⟩ := h
    rw [(adicOfIrreducible_eq_adicOfIrreducible_iff hq (irreducible_X_sub_C _)).mpr ha]
    exact .inr ⟨_, ord_adicOfIrreducible_X_sub_C_algebraMap_ratFunc a⟩
  · simp only [not_exists] at h
    exact .inl fun x hx ↦ ord_adicOfIrreducible_algebraMap_ratFunc_eq_zero hq h hx

/-- An element of `K` integral over an algebraically closed subfield `k` lies in `k`. -/
theorem mem_range_of_isIntegral [IsAlgClosed k] {x : K} (hx : IsIntegral k x) :
    x ∈ (algebraMap k K).range := by
  have : Algebra.IsAlgebraic k (IntermediateField.adjoin k {x}) :=
    IntermediateField.isAlgebraic_adjoin_simple hx
  have hmem := IntermediateField.mem_adjoin_simple_self k x
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin k {x})]
    at hmem
  exact IntermediateField.mem_bot.mp hmem

/-- **`k(X)` is algebraically closed in `K(X)`** when `k` is algebraically closed.

An element `y` of `K(X)` algebraic over `k(X)` has a multiple `r y`, with `0 ≠ r ∈ k[X]`, that
is integral over `k[X]`, hence over `K[X]`, hence lies in the integrally closed `K[X]`. A
polynomial over `K` integral over `k[X]` has coefficients integral over `k`
(`IsIntegral.coeff`, Stacks 00H0), which lie in `k`. So `r y` and `y` come from `k(X)`. -/
theorem mem_range_algebraMap_ratFunc_of_isAlgebraic [IsAlgClosed k] {y : K⟮X⟯}
    (hy : IsAlgebraic k⟮X⟯ y) : y ∈ (algebraMap k⟮X⟯ K⟮X⟯).range := by
  obtain ⟨r, hr, hint⟩ :=
    ((IsFractionRing.isAlgebraic_iff k[X] k⟮X⟯ K⟮X⟯).mpr hy).exists_integral_multiple
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hint.tower_top (A := K[X]))
  have hwint : IsIntegral k[X] w := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom k[X] K[X] K⟮X⟯)
      (RatFunc.algebraMap_injective K), IsScalarTower.coe_toAlgHom', hw]
    exact hint
  obtain ⟨w₀, rfl⟩ := (mem_lifts w).mp
    ((lifts_iff_coeff_lifts w).mpr fun n ↦ mem_range_of_isIntegral (hwint.coeff n))
  have hr' : algebraMap k[X] K⟮X⟯ r ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] K⟮X⟯)).mpr hr
  refine ⟨algebraMap k[X] k⟮X⟯ w₀ / algebraMap k[X] k⟮X⟯ r, ?_⟩
  rw [map_div₀, algebraMap_ratFunc_algebraMap, hw,
    ← IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K⟮X⟯, Algebra.smul_def, mul_div_cancel_left₀ _ hr']

end RatFunc

section NormalForm

variable {k₀ K T₀ T : Type*} [Field k₀] [Field K] [Field T₀] [Field T]
  [Algebra k₀ K] [Algebra k₀ T₀] [Algebra K T] [Algebra T₀ T]

variable (k₀ K T₀ T) in
/-- **Normal form of `T₀ ⊆ T`.** If `T₀ ≅ k₀(t)`, `T ≅ K(t)` and `T` is generated over `K` by the
image of `T₀`, then `T₀ → T` is isomorphic to the inclusion `k₀(X) → K(X)`.

Let `g ∈ T` be the image of the generator `X` of `T₀`. The image of `T₀` is `k₀(g)`, so
`T = K(g)`. As `T ≅ K(t)` is not algebraic over `K`, `g` is transcendental over `K`, and
`X ↦ g` is a `K`-isomorphism `K(X) ≅ T` (`RatFunc.algEquivOfTranscendental`) extending
`k₀(X) ≅ T₀`. No Lüroth theorem is needed. -/
theorem exists_algEquiv_ratFunc [Algebra k₀ T] [IsScalarTower k₀ T₀ T] [IsScalarTower k₀ K T]
    (hT₀ : Nonempty (T₀ ≃ₐ[k₀] RatFunc k₀))
    (hT : Nonempty (T ≃ₐ[K] RatFunc K))
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap T₀ T)) = ⊤) :
    ∃ (e₀ : T₀ ≃ₐ[k₀] RatFunc k₀) (e : T ≃ₐ[K] RatFunc K),
      ∀ y : T₀, e (algebraMap T₀ T y) = algebraMap k₀⟮X⟯ K⟮X⟯ (e₀ y) := by
  obtain ⟨e₀⟩ := hT₀
  obtain ⟨t⟩ := hT
  obtain ⟨g, hg⟩ : ∃ g : T, g = algebraMap T₀ T (e₀.symm RatFunc.X) := ⟨_, rfl⟩
  -- `k₀[X] → T₀ → T` is evaluation at `g`
  have hval (p : k₀[X]) : algebraMap T₀ T (e₀.symm (algebraMap k₀[X] k₀⟮X⟯ p)) = aeval g p := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap, ← aeval_algHom_apply, hg, aeval_algebraMap_apply]
  have hval' (r : k₀⟮X⟯) : algebraMap T₀ T (e₀.symm r) = aeval g r.num / aeval g r.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, map_div₀, hval, hval]
  have hmem (p : k₀[X]) : aeval g p ∈ IntermediateField.adjoin K {g} := by
    rw [← aeval_map_algebraMap K]
    exact IntermediateField.algebra_adjoin_le_adjoin K {g} (aeval_mem_adjoin_singleton K g)
  -- `T = K(g)`
  have hadj : IntermediateField.adjoin K {g} = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    rw [← e₀.symm_apply_apply y, hval']
    exact div_mem (hmem _) (hmem _)
  -- `g` is transcendental over `K`, since `T ≅ K(t)` is not algebraic over `K`
  have htr : Transcendental K g := by
    intro halg
    have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {g}) :=
      IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have hm : t.symm RatFunc.X ∈ IntermediateField.adjoin K {g} := by
      rw [hadj]
      exact IntermediateField.mem_top
    have hX : IsAlgebraic K (t.symm RatFunc.X) :=
      (IntermediateField.isAlgebraic_iff (x := ⟨_, hm⟩)).mp (Algebra.IsAlgebraic.isAlgebraic _)
    exact RatFunc.transcendental_X (by simpa using hX.algHom (t : T →ₐ[K] K⟮X⟯))
  -- the `K`-isomorphism `K(X) ≅ T`, `X ↦ g`
  let ψ : K⟮X⟯ ≃ₐ[K] T := (RatFunc.algEquivOfTranscendental g htr).trans
    ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv)
  have hψ (p : K[X]) : ψ (algebraMap K[X] K⟮X⟯ p) = aeval g p := by
    simp [ψ]
  have hψι (r : k₀⟮X⟯) : ψ (algebraMap k₀⟮X⟯ K⟮X⟯ r) = aeval g r.num / aeval g r.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, map_div₀, algebraMap_ratFunc_algebraMap, algebraMap_ratFunc_algebraMap, hψ, hψ,
      aeval_map_algebraMap, aeval_map_algebraMap]
  refine ⟨e₀, ψ.symm, fun y ↦ ?_⟩
  rw [AlgEquiv.symm_apply_eq, hψι, ← hval', e₀.symm_apply_apply]

/-- `mem_range_of_isAlgebraic` for `T₀ → T` in normal form: `T₀` is algebraically closed
in `T`. -/
theorem mem_range_of_isAlgebraic_of_algEquiv [IsAlgClosed k₀] (e₀ : T₀ ≃ₐ[k₀] RatFunc k₀)
    (e : T ≃ₐ[K] RatFunc K)
    (he : ∀ y : T₀, e (algebraMap T₀ T y) = algebraMap k₀⟮X⟯ K⟮X⟯ (e₀ y)) {x : T}
    (hx : IsAlgebraic T₀ x) : x ∈ (algebraMap T₀ T).range := by
  have hcomp : (algebraMap k₀⟮X⟯ K⟮X⟯).comp (e₀ : T₀ →+* k₀⟮X⟯) =
      (e : T →+* K⟮X⟯).comp (algebraMap T₀ T) :=
    RingHom.ext fun y ↦ (he y).symm
  obtain ⟨z, hz⟩ := mem_range_algebraMap_ratFunc_of_isAlgebraic
    ((isAlgebraic_ringHom_iff_of_comp_eq e₀ e e.injective hcomp).mpr hx)
  refine ⟨e₀.symm z, e.injective ?_⟩
  rw [he, AlgEquiv.apply_symm_apply, hz]

end NormalForm

section Places

variable {k₀ K T₀ T : Type} [Field k₀] [Field K] [Field T₀] [Field T]
  [Algebra k₀ K] [Algebra k₀ T₀] [Algebra K T] [Algebra T₀ T]

/-- `existsUnique_place_above` for `T₀ → T` in normal form. -/
theorem existsUnique_place_above_of_algEquiv [IsAlgClosed k₀] (e₀ : T₀ ≃ₐ[k₀] RatFunc k₀)
    (e : T ≃ₐ[K] RatFunc K)
    (he : ∀ y : T₀, e (algebraMap T₀ T y) = algebraMap k₀⟮X⟯ K⟮X⟯ (e₀ y))
    (P₀ : Place k₀ T₀) : ∃! P : Place K T, ∀ x : T₀, P.ord (algebraMap T₀ T x) = P₀.ord x := by
  obtain ⟨Q, hQ, hQu⟩ := existsUnique_ord_algebraMap_ratFunc (K := K) (Place.tauCetiEquiv e₀ P₀)
  refine ⟨(Place.tauCetiEquiv e).symm Q, fun x ↦ ?_, fun P hP ↦ ?_⟩
  · rw [← Place.ord_tauCetiEquiv e, Equiv.apply_symm_apply, he, hQ, Place.ord_tauCetiEquiv]
  · rw [Equiv.eq_symm_apply]
    refine hQu _ fun z ↦ ?_
    obtain ⟨y, rfl⟩ := e₀.surjective z
    rw [← he, Place.ord_tauCetiEquiv, hP, Place.ord_tauCetiEquiv]

/-- `restrict_trivial_or_place` for `T₀ → T` in normal form. -/
theorem restrict_trivial_or_place_of_algEquiv [IsAlgClosed k₀] (e₀ : T₀ ≃ₐ[k₀] RatFunc k₀)
    (e : T ≃ₐ[K] RatFunc K)
    (he : ∀ y : T₀, e (algebraMap T₀ T y) = algebraMap k₀⟮X⟯ K⟮X⟯ (e₀ y)) (P : Place K T) :
    (∀ x : T₀, x ≠ 0 → P.ord (algebraMap T₀ T x) = 0) ∨
      ∃ P₀ : Place k₀ T₀, ∀ x : T₀, P.ord (algebraMap T₀ T x) = P₀.ord x := by
  rcases ord_algebraMap_ratFunc_eq_zero_or_exists (k := k₀) (Place.tauCetiEquiv e P) with
    h | ⟨Q₀, hQ₀⟩
  · refine .inl fun x hx ↦ ?_
    rw [← Place.ord_tauCetiEquiv e, he]
    exact h _ ((map_ne_zero e₀).mpr hx)
  · refine .inr ⟨(Place.tauCetiEquiv e₀).symm Q₀, fun x ↦ ?_⟩
    rw [← Place.ord_tauCetiEquiv e, he, hQ₀, ← Place.ord_tauCetiEquiv e₀, Equiv.apply_symm_apply]

end Places

end SectionConjecture.Standard.RatFuncConstantExtension
