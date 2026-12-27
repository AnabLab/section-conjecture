import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz

/-!
# General linear projections of a cone

The finite projections in §8 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`08-cut.tex`, lines 47–62), in terms of cones. Let `V` be a cone in `k ^ σ` whose ideal `I` has
height at least `|σ| - D`, and let `T` be a subspace of dimension `D`, the tangent space of `V` at
a point `v₀ ∈ T`. Let `K` be an infinite subfield of `k`. Then there are `D` linear forms over `K`
which have no common zero on `V` apart from the origin, are independent on `T`, and of which the
first does not vanish at `v₀` (`exists_forms`). They are chosen one after the other. Each choice
avoids finitely many proper subspaces.

The first property makes the coordinate ring of `V` integral over the polynomials in the forms
(`proj_isIntegral`).
-/

open MvPolynomial

namespace SectionConjecture.Phase2.FiniteProjection

variable {K k σ : Type} [Field K] [Field k] [Algebra K k] [Fintype σ]

/-- The linear form with coefficients `L`. -/
noncomputable def lin (L : σ → k) : MvPolynomial σ k := ∑ i, C (L i) * X i

/-- A linear form is homogeneous of degree one. -/
theorem isHomogeneous_lin (L : σ → k) : (lin L).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using (isHomogeneous_C σ (L i)).mul (isHomogeneous_X k i)

/-- The value of a linear form. -/
@[simp]
theorem aeval_lin {A : Type*} [CommRing A] [Algebra k A] (L : σ → k) (v : σ → A) :
    aeval v (lin L) = ∑ i, algebraMap k A (L i) * v i := by
  simp [lin]

/-- A set of vectors closed under scaling. -/
def IsCone (V : Set (σ → k)) : Prop := ∀ v ∈ V, ∀ c : k, c • v ∈ V

omit [Fintype σ] in
/-- The value of a form of degree `n` at a multiple of a point. -/
theorem aeval_smul_of_isHomogeneous {A : Type*} [CommRing A] [Algebra k A] {P : MvPolynomial σ k}
    {n : ℕ} (hP : P.IsHomogeneous n) (c : A) (v : σ → A) :
    aeval (c • v) P = c ^ n * aeval v P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h : ∑ i ∈ a.support, a i = n := by
    have := hP (mem_support_iff.mp ha)
    rwa [Finsupp.weight_apply, Finsupp.sum, Finset.sum_congr rfl (fun i _ => by
      rw [Pi.one_apply, smul_eq_mul, mul_one])] at this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring

omit [Fintype σ] in
/-- The ideal of a cone contains the homogeneous components of its elements. -/
theorem homogeneousComponent_mem [Infinite k] {V : Set (σ → k)} (hV : IsCone V)
    {P : MvPolynomial σ k} (hP : P ∈ vanishingIdeal k V) (n : ℕ) :
    homogeneousComponent n P ∈ vanishingIdeal k V := by
  rw [mem_vanishingIdeal_iff] at hP ⊢
  intro v hv
  let q : Polynomial k := ∑ m ∈ Finset.range (P.totalDegree + 1),
    Polynomial.monomial m (aeval v (homogeneousComponent m P))
  have hq : q = 0 := by
    refine Polynomial.funext fun c => ?_
    have h := hP _ (hV v hv c)
    rw [← sum_homogeneousComponent P, map_sum] at h
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_zero]
    rw [← h]
    exact Finset.sum_congr rfl fun m _ => by
      rw [aeval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous m P), mul_comm]
  by_cases hn : n ≤ P.totalDegree
  · have := congrArg (Polynomial.coeff · n) hq
    simpa [q, Polynomial.coeff_monomial, Nat.lt_succ_iff, hn] using this
  · rw [homogeneousComponent_eq_zero _ _ (not_le.mp hn), map_zero]

omit [Fintype σ] in
/-- A homogeneous polynomial which vanishes after putting one variable equal to one is zero. -/
theorem eq_zero_of_dehomogenize [Infinite k] {G : MvPolynomial σ k} {n : ℕ}
    (hG : G.IsHomogeneous n) (o : σ) (h : ∀ v : σ → k, v o = 1 → aeval v G = 0) : G = 0 := by
  have h0 : X o * G = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [map_mul, eval_X, map_zero]
    by_cases hv : v o = 0
    · rw [hv, zero_mul]
    · have h1 := aeval_smul_of_isHomogeneous hG (v o) ((v o)⁻¹ • v)
      rw [smul_smul, mul_inv_cancel₀ hv, one_smul,
        h ((v o)⁻¹ • v) (by simp [hv]), mul_zero] at h1
      rw [show eval v G = aeval v G from rfl, h1, mul_zero]
  exact (mul_eq_zero.mp h0).resolve_left (X_ne_zero o)

/-- Finitely many proper subspaces of `k ^ σ` do not contain all vectors over an infinite
subfield. -/
theorem exists_notMem_of_ne_top [Infinite K] (S : Set (Submodule k (σ → k))) (hS : S.Finite)
    (h : ∀ U ∈ S, U ≠ ⊤) : ∃ L : σ → K, ∀ U ∈ S, algebraMap K k ∘ L ∉ U := by
  classical
  let f : Submodule k (σ → k) → Subspace K (σ → K) := fun U =>
    (U.restrictScalars K).comap ((Algebra.linearMap K k).compLeft σ)
  have hne : (⊤ : Subspace K (σ → K)) ∉ hS.toFinset.image f := by
    intro ht
    obtain ⟨U, hU, hUt⟩ := Finset.mem_image.mp ht
    refine h U (hS.mem_toFinset.mp hU) (eq_top_iff.mpr ?_)
    rw [← (Pi.basisFun k σ).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : Pi.single i (1 : K) ∈ f U := hUt ▸ Submodule.mem_top
    have h2 : (Algebra.linearMap K k).compLeft σ (Pi.single i (1 : K)) ∈ U := this
    have h3 : (Algebra.linearMap K k).compLeft σ (Pi.single i (1 : K)) = Pi.basisFun k σ i := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    exact h3 ▸ h2
  have hu := Subspace.biUnion_ne_univ_of_top_notMem hne
  obtain ⟨L, hL⟩ := (Set.ne_univ_iff_exists_notMem _).mp hu
  refine ⟨L, fun U hU hLU => hL ?_⟩
  exact Set.mem_biUnion (Finset.mem_image_of_mem f (hS.mem_toFinset.mpr hU)) hLU

/-- The linear forms in an ideal. -/
noncomputable def linMem (q : Ideal (MvPolynomial σ k)) : Submodule k (σ → k) :=
  (q.restrictScalars k).comap (Fintype.linearCombination k (X : σ → MvPolynomial σ k))

/-- Membership in `linMem`. -/
theorem mem_linMem {q : Ideal (MvPolynomial σ k)} {L : σ → k} : L ∈ linMem q ↔ lin L ∈ q := by
  simp [linMem, Fintype.linearCombination_apply, lin, smul_eq_C_mul]

/-- If all linear forms lie in an ideal, so do the variables. -/
theorem X_mem_of_linMem_eq_top {q : Ideal (MvPolynomial σ k)} (h : linMem q = ⊤) (i : σ) :
    X i ∈ q := by
  classical
  have : Pi.single i (1 : k) ∈ linMem q := h ▸ Submodule.mem_top
  rw [mem_linMem] at this
  convert this using 1
  rw [lin, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The annihilator of a vector. -/
noncomputable def ann (v : σ → k) : Submodule k (σ → k) :=
  LinearMap.ker (Fintype.linearCombination k v)

/-- Membership in `ann`. -/
theorem mem_ann {v L : σ → k} : L ∈ ann v ↔ ∑ i, L i * v i = 0 := by
  simp [ann, Fintype.linearCombination_apply]

/-- Some linear form does not vanish at a nonzero vector. -/
theorem ann_ne_top {v : σ → k} (hv : v ≠ 0) : ann v ≠ ⊤ := by
  classical
  intro h
  refine hv (funext fun i => ?_)
  have : Pi.single i (1 : k) ∈ ann v := h ▸ Submodule.mem_top
  simpa [mem_ann, Pi.single_apply] using this

/-- The common zeros of linear forms. -/
noncomputable def common {n : ℕ} (L : Fin n → σ → k) : Submodule k (σ → k) :=
  LinearMap.ker (LinearMap.pi fun i => Fintype.linearCombination k (L i))

/-- Membership in `common`. -/
theorem mem_common {n : ℕ} {L : Fin n → σ → k} {t : σ → k} :
    t ∈ common L ↔ ∀ i, ∑ j, L i j * t j = 0 := by
  simp [common, funext_iff, Fintype.linearCombination_apply, mul_comm]

private theorem exists_forms_aux [Infinite K] (I : Ideal (MvPolynomial σ k))
    (T : Submodule k (σ → k)) {v₀ : σ → k} (hv₀ : v₀ ≠ 0) (D : ℕ)
    (hT : Module.finrank k T ≤ D) (hI : (Fintype.card σ : ℕ∞) ≤ I.height + D)
    (n m : ℕ) (hnm : n + m = D) :
    ∃ L : Fin n → σ → K, (∀ i, ∑ j, algebraMap K k (L i j) * v₀ j ≠ 0) ∧
      Module.finrank k (T ⊓ common fun i => algebraMap K k ∘ L i : Submodule k (σ → k)) ≤ m ∧
      ∀ q ∈ (I ⊔ Ideal.span (Set.range fun i => lin (algebraMap K k ∘ L i))).minimalPrimes,
        (∀ j, X j ∈ q) ∨ (Fintype.card σ : ℕ∞) ≤ q.height + m := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = D := by omega
    refine ⟨Fin.elim0, fun i => i.elim0, (Submodule.finrank_mono inf_le_left).trans hT,
      fun q hq => .inr (hI.trans ?_)⟩
    have : q.IsPrime := hq.1.1
    gcongr
    exact le_sup_left.trans hq.1.2
  | succ n ih =>
    obtain ⟨L, hL, hU, hq⟩ := ih (m + 1) (by omega)
    set U := (T ⊓ common fun i => algebraMap K k ∘ L i : Submodule k (σ → k)) with hUdef
    set J := I ⊔ Ideal.span (Set.range fun i => lin (algebraMap K k ∘ L i))
    obtain ⟨t, ht0, ht⟩ : ∃ t : σ → k, t ≠ 0 ∧ (U ≠ ⊥ → t ∈ U) := by
      by_cases h : U = ⊥
      · exact ⟨v₀, hv₀, fun h' => (h' h).elim⟩
      · obtain ⟨t, ht, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
        exact ⟨t, h0, fun _ => ht⟩
    obtain ⟨M, hM⟩ := exists_notMem_of_ne_top (K := K)
      ({ann v₀, ann t} ∪ linMem '' {q ∈ J.minimalPrimes | ¬ ∀ j, X j ∈ q})
      ((Set.toFinite _).union (((Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).subset
        fun q hq => hq.1).image _)) (by
        rintro _ ((rfl | rfl) | ⟨q, hq, rfl⟩)
        · exact ann_ne_top hv₀
        · exact ann_ne_top ht0
        · exact fun h => hq.2 (X_mem_of_linMem_eq_top h))
    refine ⟨Fin.snoc L M, ?_, ?_, fun q hq' => ?_⟩
    · refine Fin.lastCases ?_ fun i => ?_
      · simpa [mem_ann] using hM (ann v₀) (.inl (.inl rfl))
      · simpa using hL i
    · have hle : (T ⊓ common fun i => algebraMap K k ∘ (Fin.snoc L M : Fin (n + 1) → σ → K) i :
          Submodule k (σ → k)) ≤ U := by
        refine inf_le_inf_left _ fun x hx => ?_
        rw [mem_common] at hx ⊢
        intro i
        simpa using hx i.castSucc
      by_cases h : U = ⊥
      · rw [h, le_bot_iff] at hle
        rw [hle, finrank_bot]
        exact Nat.zero_le _
      · refine Nat.lt_succ_iff.mp ((Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne hle fun he => ?_)).trans_le hU)
        have h0 := ht h
        rw [← he] at h0
        have h1 := mem_common.mp h0.2
        exact hM (ann t) (.inl (.inr rfl)) (mem_ann.mpr (by simpa using h1 (Fin.last n)))
    · have : q.IsPrime := hq'.1.1
      have hJ : J ≤ q := by
        refine le_trans (sup_le_sup_left (Ideal.span_mono ?_) _) hq'.1.2
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, by simp⟩
      obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le hJ
      have : p.IsPrime := hp.1.1
      by_cases hX : ∀ j, X j ∈ p
      · exact .inl fun j => hpq (hX j)
      · right
        have hlt : p < q := by
          refine lt_of_le_of_ne hpq ?_
          rintro rfl
          refine hM (linMem p) (.inr ⟨p, ⟨hp, hX⟩, rfl⟩) (mem_linMem.mpr (hq'.1.2 ?_))
          exact Ideal.mem_sup_right (Ideal.subset_span ⟨Fin.last n, by simp⟩)
        refine ((hq p hp).resolve_left hX).trans ?_
        rw [Nat.cast_succ, add_comm (m : ℕ∞), ← add_assoc]
        gcongr
        exact Ideal.height_add_one_le_of_lt_of_isPrime hlt

/-- **General linear forms** (§8, `08-cut.tex`, lines 47–62): forms over an infinite subfield
which cut the cone `V` down to the origin and are independent on `T`. -/
theorem exists_forms [Infinite K] [IsAlgClosed k] {V : Set (σ → k)} (hV : IsCone V)
    (T : Submodule k (σ → k)) {v₀ : σ → k} (hv₀ : v₀ ≠ 0) (D : ℕ)
    (hT : Module.finrank k T ≤ D)
    (hI : (Fintype.card σ : ℕ∞) ≤ (vanishingIdeal k V).height + D) :
    ∃ L : Fin D → σ → K, (∀ i, ∑ j, algebraMap K k (L i j) * v₀ j ≠ 0) ∧
      (∀ t ∈ T, (∀ i, ∑ j, algebraMap K k (L i j) * t j = 0) → t = 0) ∧
      ∀ q : Ideal (MvPolynomial σ k), q.IsPrime → vanishingIdeal k V ≤ q →
        (∀ i, lin (algebraMap K k ∘ L i) ∈ q) → ∀ j, X j ∈ q := by
  have : Infinite k := Infinite.of_injective _ (algebraMap K k).injective
  obtain ⟨L, hL, hU, hq⟩ := exists_forms_aux (K := K) _ T hv₀ D hT hI D 0 (by omega)
  refine ⟨L, hL, fun t ht h => ?_, fun q hq' hIq hLq j => ?_⟩
  · have h0 := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hU)
    have : t ∈ (T ⊓ common fun i => algebraMap K k ∘ L i : Submodule k (σ → k)) :=
      ⟨ht, mem_common.mpr h⟩
    rwa [h0, Submodule.mem_bot] at this
  · have hle : vanishingIdeal k V ⊔ Ideal.span (Set.range fun i => lin (algebraMap K k ∘ L i)) ≤
        q := sup_le hIq (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hLq i))
    obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le hle
    refine hpq ?_
    by_contra hX
    have : p.IsPrime := hp.1.1
    have hh := (hq p hp).resolve_left fun h => hX (h j)
    rw [Nat.cast_zero, add_zero] at hh
    have hdim : ringKrullDim (MvPolynomial σ k) = Fintype.card σ := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add, Nat.card_eq_fintype_card]
    have hmax : p.IsMaximal := by
      have : FiniteRingKrullDim (MvPolynomial σ k) := finiteRingKrullDim_iff_ne_bot_and_top.mpr
        (by rw [hdim]; exact ⟨WithBot.coe_ne_bot,
          fun h => ENat.natCast_ne_top _ (WithBot.coe_injective h)⟩)
      refine Ideal.isMaximal_of_height_eq_ringKrullDim (le_antisymm
        (Ideal.height_le_ringKrullDim_of_ne_top hp.1.1.ne_top) ?_)
      rw [hdim]
      exact_mod_cast hh
    obtain ⟨v, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hmax
    -- the ideal of the line through `v`
    let φ : MvPolynomial σ k →ₐ[k] Polynomial k :=
      aeval fun i => Polynomial.C (v i) * Polynomial.X
    have hφ (P : MvPolynomial σ k) (c : k) : (φ P).eval c = aeval (c • v) P := by
      have : (Polynomial.aeval c).comp φ = aeval (R := k) (c • v) := by
        ext i
        rw [AlgHom.comp_apply, aeval_X, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Pi.smul_apply, smul_eq_mul, mul_comm, Algebra.algebraMap_self_apply]
      rw [← this, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval]
    have hker : RingHom.ker φ.toRingHom ≤ vanishingIdeal k {v} := fun P hP => by
      rw [mem_vanishingIdeal_singleton_iff, ← one_smul k v, ← hφ]
      rw [show φ P = 0 from hP, Polynomial.eval_zero]
    have hzero {P : MvPolynomial σ k} (hP : ∀ c : k, aeval (c • v) P = 0) :
        P ∈ RingHom.ker φ.toRingHom :=
      Polynomial.funext fun c => by
        rw [Polynomial.eval_zero]
        exact (hφ P c).trans (hP c)
    have hge : vanishingIdeal k V ⊔
        Ideal.span (Set.range fun i => lin (algebraMap K k ∘ L i)) ≤ RingHom.ker φ.toRingHom := by
      refine sup_le (fun P hP => hzero fun c => ?_) (Ideal.span_le.mpr ?_)
      · rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [aeval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous n P)]
        have := hp.1.2 (Ideal.mem_sup_left (homogeneousComponent_mem hV hP n))
        rw [(mem_vanishingIdeal_singleton_iff _ _).mp this, mul_zero]
      · rintro _ ⟨i, rfl⟩
        refine hzero fun c => ?_
        rw [aeval_smul_of_isHomogeneous (isHomogeneous_lin _)]
        have := hp.1.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
        rw [(mem_vanishingIdeal_singleton_iff _ _).mp this, mul_zero]
    have := hp.2 ⟨RingHom.ker_isPrime _, hge⟩ hker
    have h1 : X j - C (v j) ∈ RingHom.ker φ.toRingHom := this (by simp)
    have h2 := congrArg (Polynomial.eval 0) (show φ (X j - C (v j)) = 0 from h1)
    simp only [map_sub, φ, aeval_X, algHom_C, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, mul_zero, Polynomial.eval_zero, zero_sub, neg_eq_zero,
      Polynomial.algebraMap_eq, Polynomial.eval_C] at h2
    exact hX ((mem_vanishingIdeal_singleton_iff _ _).mpr (by simp [h2]))

omit [Fintype σ] in
/-- The components of a product with a homogeneous factor. -/
theorem homogeneousComponent_mul_left {P Q : MvPolynomial σ k} {e : ℕ} (hP : P.IsHomogeneous e)
    (n : ℕ) : homogeneousComponent (e + n) (P * Q) = P * homogeneousComponent n Q := by
  conv_lhs => rw [← sum_homogeneousComponent Q, Finset.mul_sum, map_sum]
  have h (m : ℕ) : homogeneousComponent (e + n) (P * homogeneousComponent m Q) =
      if m = n then P * homogeneousComponent m Q else 0 := by
    rw [homogeneousComponent_of_mem (hP.mul (homogeneousComponent_isHomogeneous m Q))]
    simp [eq_comm]
  simp only [h, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hn
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (not_le.mp hn), mul_zero]

omit [Fintype σ] in
/-- Substitution of linear forms commutes with homogeneous components. -/
theorem homogeneousComponent_aeval {τ : Type*} {l : τ → MvPolynomial σ k}
    (hl : ∀ i, (l i).IsHomogeneous 1) (G : MvPolynomial τ k) (N : ℕ) :
    homogeneousComponent N (aeval l G) = aeval l (homogeneousComponent N G) := by
  conv_lhs => rw [← sum_homogeneousComponent G, map_sum, map_sum]
  have h (m : ℕ) : homogeneousComponent N (aeval l (homogeneousComponent m G)) =
      if m = N then aeval l (homogeneousComponent m G) else 0 := by
    have h1 := (homogeneousComponent_isHomogeneous m G).aeval l hl
    rw [one_mul] at h1
    rw [homogeneousComponent_of_mem h1]
    simp only [eq_comm]
  simp only [h, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hn
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (not_le.mp hn), map_zero]

variable {D : ℕ} {V : Set (σ → k)}

/-- The images of the linear forms in the coordinate ring of `V` give the projection. -/
noncomputable def proj (V : Set (σ → k)) (L : Fin D → σ → k) :
    MvPolynomial (Fin D) k →ₐ[k] MvPolynomial σ k ⧸ vanishingIdeal k V :=
  aeval fun i => Ideal.Quotient.mk _ (lin (L i))

/-- The projection substitutes the linear forms. -/
theorem proj_apply (L : Fin D → σ → k) (P : MvPolynomial (Fin D) k) :
    proj V L P = Ideal.Quotient.mk _ (aeval (fun i => lin (L i)) P) := by
  have : proj V L = (Ideal.Quotient.mkₐ k _).comp (aeval fun i => lin (L i)) := by
    ext i
    simp [proj]
  rw [this]
  rfl

/-- **The projection is finite** (§8, `08-cut.tex`, lines 47–62): the coordinate ring of the cone
is integral over the polynomials in linear forms without common zero on the cone. -/
theorem proj_isIntegral [Infinite k] (hV : IsCone V) (L : Fin D → σ → k)
    (hL : ∀ q : Ideal (MvPolynomial σ k), q.IsPrime → vanishingIdeal k V ≤ q →
      (∀ i, lin (L i) ∈ q) → ∀ j, X j ∈ q) : (proj V L).toRingHom.IsIntegral := by
  classical
  set I := vanishingIdeal k V
  -- a power of each variable is a combination of the linear forms
  have h1 (j : σ) : ∃ N, (X j : MvPolynomial σ k) ^ N ∈
      I ⊔ Ideal.span (Set.range fun i => lin (L i)) := by
    have : X j ∈ (I ⊔ Ideal.span (Set.range fun i => lin (L i))).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro q ⟨hq, hqp⟩
      exact hL q hqp (le_sup_left.trans hq)
        (fun i => hq (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))) j
    exact this
  choose N₀ hN₀ using h1
  let N := ∑ j, N₀ j + 1
  have h2 (j : σ) : ∃ a : Fin D → MvPolynomial σ k, (∀ i, (a i).IsHomogeneous (N - 1)) ∧
      X j ^ N - ∑ i, lin (L i) * a i ∈ I := by
    have hN : (X j : MvPolynomial σ k) ^ N ∈
        I ⊔ Ideal.span (Set.range fun i => lin (L i)) := by
      refine Ideal.mem_of_dvd _ (pow_dvd_pow _ ?_) (hN₀ j)
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_succ _)
    obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hN
    obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hs
    refine ⟨fun i => homogeneousComponent (N - 1) (a i),
      fun i => homogeneousComponent_isHomogeneous _ _, ?_⟩
    have h := congrArg (homogeneousComponent N) hrs
    rw [map_add, map_sum, homogeneousComponent_of_mem (isHomogeneous_X_pow j N),
      ite_eq_left rfl] at h
    rw [← h, sub_eq_add_neg, add_assoc, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
      Finset.sum_eq_zero fun i _ => ?_, add_zero]
    · exact homogeneousComponent_mem hV hr N
    · have hN1 : N = 1 + (N - 1) := by simp only [N]; omega
      rw [mul_comm (a i), sub_eq_zero]
      conv_lhs => rw [hN1]
      exact homogeneousComponent_mul_left (isHomogeneous_lin _) _
  choose a ha haI using h2
  let f := (proj V L).toRingHom
  let _ : Algebra (MvPolynomial (Fin D) k) (MvPolynomial σ k ⧸ I) := f.toAlgebra
  have hsm (P : MvPolynomial (Fin D) k) (x : MvPolynomial σ k ⧸ I) : P • x = proj V L P * x := rfl
  let M := Fintype.card σ * N + 1
  let S : Set (MvPolynomial σ k ⧸ I) :=
    (fun α : σ →₀ ℕ => Ideal.Quotient.mk I (monomial α 1)) '' {α | α.degree < M}
  have hS : S.Finite := (Finsupp.finite_of_degree_lt _).image _
  have key (n : ℕ) : ∀ P : MvPolynomial σ k, P.IsHomogeneous n →
      Ideal.Quotient.mk I P ∈ Submodule.span (MvPolynomial (Fin D) k) S := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro P hP
    rw [P.as_sum, map_sum]
    refine Submodule.sum_mem _ fun α hα => ?_
    have hdeg : α.degree = n := by
      have := hP (mem_support_iff.mp hα)
      rw [Finsupp.degree_eq_weight_one]
      exact this
    have hc : Ideal.Quotient.mk I (monomial α (P.coeff α)) =
        (C (P.coeff α) : MvPolynomial (Fin D) k) • Ideal.Quotient.mk I (monomial α 1) := by
      rw [hsm, proj_apply, algHom_C, ← map_mul, algebraMap_eq, C_mul_monomial, mul_one]
    rw [hc]
    refine Submodule.smul_mem _ _ ?_
    by_cases hn : n < M
    · exact Submodule.subset_span ⟨α, by simpa [hdeg] using hn, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, N ≤ α j := by
      by_contra! h
      have : α.degree ≤ ∑ _j : σ, N := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.sum_le_sum fun j _ => (h j).le
      simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ] at this
      omega
    let β := α - Finsupp.single j N
    have hβ : α = Finsupp.single j N + β :=
      (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hj)).symm
    have hβd : N + β.degree = n := by
      conv_rhs => rw [← hdeg, hβ, map_add, Finsupp.degree_single]
    have hm : Ideal.Quotient.mk I (monomial α 1) =
        ∑ i, (X i : MvPolynomial (Fin D) k) • Ideal.Quotient.mk I (a j i * monomial β 1) := by
      have h3 : (monomial α (1 : k)) - ∑ i, lin (L i) * (a j i * monomial β 1) ∈ I := by
        have h4 := I.mul_mem_right (monomial β 1) (haI j)
        rw [sub_mul, Finset.sum_mul, X_pow_eq_monomial, monomial_mul_monomial, ← hβ, mul_one] at h4
        simpa only [mul_assoc] using h4
      rw [← sub_eq_zero, ← Ideal.Quotient.eq_zero_iff_mem.mpr h3, map_sub, map_sum]
      simp only [hsm, proj_apply, aeval_X, map_mul]
      rfl
    rw [hm]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have hN1 : 0 < N := Nat.succ_pos _
    refine ih (N - 1 + β.degree) (by omega) _ ((ha j i).mul (isHomogeneous_monomial 1 rfl))
  have hfin : Module.Finite (MvPolynomial (Fin D) k) (MvPolynomial σ k ⧸ I) := by
    refine ⟨⟨hS.toFinset, ?_⟩⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    rintro x -
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← sum_homogeneousComponent P, map_sum]
    exact Submodule.sum_mem _ fun n _ => key n _ (homogeneousComponent_isHomogeneous n P)
  exact fun x => (Algebra.IsIntegral.of_finite (MvPolynomial (Fin D) k) _).isIntegral x

end SectionConjecture.Phase2.FiniteProjection
