import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Nullstellensatz

/-!
# Irreducibility of a plane curve after specializing the constants

Let `k₀ ⊆ K` be algebraically closed fields and let `p ∈ K[X][Y]` be monic in `Y` and
irreducible. There is a finite set `F ⊆ K` such that, for every `k₀`-subalgebra `R ⊆ K` that
contains `F` and the coefficients of `p`, and for every `k₀`-point `φ : R → k₀`, the specialized
polynomial `φ(p) ∈ k₀[X][Y]` is irreducible (`exists_finite_irreducible_specialization`).

This is the elementary form of the Bertini–Noether theorem that the proof of Landesman,
*Invariance of the tame fundamental group under base change between algebraically closed fields*,
Lemma 2.6, needs. A factorization of a polynomial monic in `Y` may be taken monic in `Y`, and the
degrees in `X` of the factors are bounded by the degree of the product. So the factorizations are
the solutions of finitely many systems of polynomial equations. None of these systems has a
solution in `K`, and by the Nullstellensatz each has a certificate `1 = ∑ cᵢ eᵢ`. The set `F`
consists of the coefficients of the `cᵢ`: a point `φ` carries the certificates to `k₀`.

The file also records that a finitely generated `k₀`-subalgebra of `K` has a `k₀`-point
(`exists_algHom_adjoin`).
-/

noncomputable section

namespace SectionConjecture.Standard.LineDescent

open Polynomial Polynomial.Bivariate

/-- A finitely generated algebra inside a field over an algebraically closed field `k₀` has a
`k₀`-point (Zariski's lemma). -/
theorem exists_algHom_adjoin (k₀ K : Type*) [Field k₀] [Field K] [IsAlgClosed k₀] [Algebra k₀ K]
    {F : Set K} (hF : F.Finite) : Nonempty (Algebra.adjoin k₀ F →ₐ[k₀] k₀) := by
  let R := Algebra.adjoin k₀ F
  have : Algebra.FiniteType k₀ R :=
    Algebra.FiniteType.adjoin_of_finite hF
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k₀ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k₀ (R ⧸ m)
  let e : k₀ ≃ₐ[k₀] (R ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId _ _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k₀ m)⟩

section Generic

variable {S S' : Type*} [CommRing S] [CommRing S']

/-- The polynomial monic in `Y` of degree `a`, with coefficients of degree at most `N` in `X`
given by `s`. -/
def genPoly (a N : ℕ) (s : Fin a × Fin (N + 1) → S) : S[X][Y] :=
  X ^ a + ∑ i : Fin a, C (∑ j : Fin (N + 1), C (s (i, j)) * X ^ (j : ℕ)) * X ^ (i : ℕ)

/-- Applying a ring homomorphism to the coefficients of the generic monic polynomial gives the
generic monic polynomial of the images of its parameters. -/
theorem genPoly_map (f : S →+* S') (a N : ℕ) (s : Fin a × Fin (N + 1) → S) :
    (genPoly a N s).map (mapRingHom f) = genPoly a N (f ∘ s) := by
  simp [genPoly, Polynomial.map_sum]

/-- The generic polynomial `genPoly a N s` is monic in `Y`. -/
theorem genPoly_monic (a N : ℕ) (s : Fin a × Fin (N + 1) → S) : (genPoly a N s).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

/-- Over a nontrivial ring, the generic polynomial `genPoly a N s` has degree `a` in `Y`. -/
theorem genPoly_natDegree [Nontrivial S] (a N : ℕ) (s : Fin a × Fin (N + 1) → S) :
    (genPoly a N s).natDegree = a := by
  apply natDegree_eq_of_degree_eq_some
  rw [genPoly, degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact degree_sum_fin_lt _

/-- Every polynomial monic in `Y`, with coefficients of bounded degree in `X`, is generic. -/
theorem eq_genPoly {G : S[X][Y]} (hG : G.Monic) {N : ℕ} (hN : ∀ i, (G.coeff i).natDegree ≤ N) :
    G = genPoly G.natDegree N fun ij ↦ (G.coeff ij.1).coeff ij.2 := by
  refine hG.as_sum.trans ?_
  rw [genPoly, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  refine (as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (hN i))).trans ?_
  rw [Finset.sum_range]

end Generic

/-- In `S[X][Y]` over a domain, the degrees in `X` of the coefficients of a factor are bounded by
those of a nonzero product. -/
theorem natDegree_coeff_le_of_mul {S : Type*} [CommRing S] [IsDomain S] {G H : S[X][Y]}
    (h0 : G * H ≠ 0) {N : ℕ} (hN : ∀ i, ((G * H).coeff i).natDegree ≤ N) (i : ℕ) :
    (G.coeff i).natDegree ≤ N := by
  have hsw (p : S[X][Y]) (i j : ℕ) : ((swap p).coeff j).coeff i = (p.coeff i).coeff j := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n f =>
      induction f using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, coeff_add, coeff_add, hp, hq, coeff_add, coeff_add]
      | monomial m r =>
        rw [swap_monomial_monomial, coeff_monomial, coeff_monomial]
        split_ifs <;> simp_all [coeff_monomial]
  have h1 : (swap G).natDegree ≤ N := by
    have h2 : swap G * swap H ≠ 0 := by
      rw [← map_mul]
      exact (map_ne_zero_iff _ swap.injective).mpr h0
    have h3 : (swap G * swap H).natDegree ≤ N := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
      ext i
      rw [← map_mul, hsw, coeff_eq_zero_of_natDegree_lt ((hN i).trans_lt hj), coeff_zero]
    rw [natDegree_mul (left_ne_zero_of_mul h2) (right_ne_zero_of_mul h2)] at h3
    omega
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  rw [← hsw, coeff_eq_zero_of_natDegree_lt (h1.trans_lt hj), coeff_zero]

/-- The equations `G * H - q` for the coefficients of a factorization of `q` into factors monic
in `Y` of degrees `a` and `b`, with coefficients of degree at most `N` in `X`. -/
def facEq {S : Type*} [CommRing S] (a b N : ℕ) (q : S[X][Y]) :
    (MvPolynomial ((Fin a × Fin (N + 1)) ⊕ (Fin b × Fin (N + 1))) S)[X][Y] :=
  genPoly a N (fun i ↦ MvPolynomial.X (.inl i)) * genPoly b N (fun i ↦ MvPolynomial.X (.inr i)) -
    q.map (mapRingHom MvPolynomial.C)

/-- The factorization equations of `q` are compatible with a change of the coefficient ring: their
image under `f` is the system of equations for the image of `q`. -/
theorem facEq_map {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (a b N : ℕ)
    (q : S[X][Y]) : (facEq a b N q).map (mapRingHom (MvPolynomial.map f)) =
      facEq a b N (q.map (mapRingHom f)) := by
  have h : (MvPolynomial.map f).comp MvPolynomial.C =
      (MvPolynomial.C (σ := (Fin a × Fin (N + 1)) ⊕ (Fin b × Fin (N + 1)))).comp f := by
    ext; simp
  simp only [facEq, Polynomial.map_sub, Polynomial.map_mul, genPoly_map, Polynomial.map_map,
    mapRingHom_comp, h]
  congr 3 <;> (ext; simp)

/-- Evaluating the factorization equations of `q` at a point `x` gives the difference between the
product of the two monic polynomials with coefficients `x` and the image of `q`. -/
theorem facEq_eval {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (a b N : ℕ)
    (q : S[X][Y]) (x : (Fin a × Fin (N + 1)) ⊕ (Fin b × Fin (N + 1)) → S') :
    (facEq a b N q).map (mapRingHom (MvPolynomial.eval₂Hom f x)) =
      genPoly a N (x ∘ .inl) * genPoly b N (x ∘ .inr) - q.map (mapRingHom f) := by
  have h : (MvPolynomial.eval₂Hom f x).comp MvPolynomial.C = f := by ext; simp
  simp only [facEq, Polynomial.map_sub, Polynomial.map_mul, genPoly_map, Polynomial.map_map,
    mapRingHom_comp, h]
  congr 3 <;> (ext; simp)

/-- The system of equations for a factorization of `p` into monic factors of given degrees, over
an algebraically closed field: if it has no solution then finitely many elements of `K` certify
this at every specialization. -/
theorem exists_finite_no_factor {k₀ K : Type*} [Field k₀] [Field K] [IsAlgClosed K]
    [Algebra k₀ K] (p : K[X][Y]) (a b N : ℕ)
    (hp : ∀ s t, genPoly a N s * genPoly b N t ≠ p) :
    ∃ F : Set K, F.Finite ∧ ∀ (R : Subalgebra k₀ K), F ⊆ R → ∀ (φ : R →ₐ[k₀] k₀) (q : R[X][Y]),
      q.map (mapRingHom (algebraMap R K)) = p →
      ∀ s t, genPoly a N s * genPoly b N t ≠ q.map (mapRingHom (φ : R →+* k₀)) := by
  classical
  let σ := (Fin a × Fin (N + 1)) ⊕ (Fin b × Fin (N + 1))
  let I : Ideal (MvPolynomial σ K) :=
    Ideal.span (Set.range fun ij : ℕ × ℕ ↦ ((facEq a b N p).coeff ij.1).coeff ij.2)
  have hI : (1 : MvPolynomial σ K) ∈ I := by
    rw [← Ideal.eq_top_iff_one]
    by_contra hne
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨x, hx⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
    have h0 := facEq_eval (RingHom.id K) a b N p x
    rw [show mapRingHom (RingHom.id K) = RingHom.id _ by simp, Polynomial.map_id] at h0
    refine hp (x ∘ .inl) (x ∘ .inr) (sub_eq_zero.mp (h0.symm.trans ?_))
    ext i j
    have h2 : ((facEq a b N p).coeff i).coeff j ∈ M := hIM (Ideal.subset_span ⟨(i, j), rfl⟩)
    rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff] at h2
    simpa [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom] using h2
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hI
  refine ⟨⋃ i ∈ c.support, ((c i).coeffs : Set K), c.support.finite_toSet.biUnion
    fun i _ ↦ (c i).coeffs.finite_toSet, fun R hR φ q hq s t hst ↦ ?_⟩
  let j : R →+* K := algebraMap R K
  have hj : Function.Injective (MvPolynomial.map (σ := σ) j) :=
    MvPolynomial.map_injective _ Subtype.val_injective
  have hlift (i : ℕ × ℕ) : ∃ d : MvPolynomial σ R, MvPolynomial.map j d = c i := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx ↦ ?_
    have hi : i ∈ c.support := by
      by_contra hi
      rw [Finsupp.notMem_support_iff.mp hi] at hx
      simp at hx
    exact ⟨⟨x, hR (Set.mem_biUnion hi hx)⟩, rfl⟩
  choose d hd using hlift
  have hE : (facEq a b N q).map (mapRingHom (MvPolynomial.map j)) = facEq a b N p := by
    rw [facEq_map, hq]
  have h1 : ∑ i ∈ c.support, d i * ((facEq a b N q).coeff i.1).coeff i.2 = 1 := by
    apply hj
    rw [map_sum, map_one, ← hc, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hd, ← hE]
    simp
  let ev : MvPolynomial σ R →+* k₀ := MvPolynomial.eval₂Hom (φ : R →+* k₀) (Sum.elim s t)
  have h2 : (facEq a b N q).map (mapRingHom ev) = 0 :=
    (facEq_eval (φ : R →+* k₀) a b N q (Sum.elim s t)).trans (sub_eq_zero.mpr hst)
  have h3 := congrArg ev h1
  rw [map_sum, map_one, Finset.sum_eq_zero] at h3
  · exact zero_ne_one h3
  intro i _
  have h4 := congrArg (fun P ↦ (P.coeff i.1).coeff i.2) h2
  simp only [coeff_map, coe_mapRingHom, coeff_zero] at h4
  rw [map_mul, h4, mul_zero]

/-- **Irreducibility after specialization.** For `p ∈ K[X][Y]` monic in `Y` and irreducible, there
is a finite set `F ⊆ K` such that the specialization of `p` at a `k₀`-point of a `k₀`-subalgebra
of `K` containing `F` and the coefficients of `p` is irreducible. -/
theorem exists_finite_irreducible_specialization {k₀ K : Type*} [Field k₀] [Field K]
    [IsAlgClosed K] [Algebra k₀ K] {p : K[X][Y]} (hm : p.Monic) (hp : Irreducible p) :
    ∃ F : Set K, F.Finite ∧ ∀ (R : Subalgebra k₀ K), F ⊆ R → ∀ (φ : R →ₐ[k₀] k₀) (q : R[X][Y]),
      q.Monic → q.map (mapRingHom (algebraMap R K)) = p →
      Irreducible (q.map (mapRingHom (φ : R →+* k₀))) := by
  classical
  let n := p.natDegree
  let N := p.support.sup fun i ↦ (p.coeff i).natDegree
  have hN (i : ℕ) : (p.coeff i).natDegree ≤ N := by
    by_cases hi : i ∈ p.support
    · exact Finset.le_sup (f := fun i ↦ (p.coeff i).natDegree) hi
    · simp [notMem_support_iff.mp hi]
  have key (b : Fin (n + 1)) (hb : 0 < (b : ℕ) ∧ (b : ℕ) < n)
      (s : Fin (n - b) × Fin (N + 1) → K) (t : Fin b × Fin (N + 1) → K) :
      genPoly (n - b) N s * genPoly b N t ≠ p := by
    intro h
    rcases hp.isUnit_or_isUnit h.symm with h1 | h1
    · have := (genPoly_monic _ _ _).eq_one_of_isUnit h1
      have h2 := genPoly_natDegree (n - b) N s
      rw [this, natDegree_one] at h2
      omega
    · have := (genPoly_monic _ _ _).eq_one_of_isUnit h1
      have h2 := genPoly_natDegree b N t
      rw [this, natDegree_one] at h2
      omega
  choose! F hF hFs using fun (b : Fin (n + 1)) (hb : 0 < (b : ℕ) ∧ (b : ℕ) < n) ↦
    exists_finite_no_factor (k₀ := k₀) p (n - b) b N (key b hb)
  refine ⟨⋃ b ∈ {b : Fin (n + 1) | 0 < (b : ℕ) ∧ (b : ℕ) < n}, F b,
    (Set.toFinite _).biUnion hF, fun R hR φ q hqm hq ↦ ?_⟩
  have hinj : Function.Injective (mapRingHom (algebraMap R K)) :=
    map_injective _ Subtype.val_injective
  have hqn : q.natDegree = n := by rw [← natDegree_map_eq_of_injective hinj, hq]
  have hqN (i : ℕ) : (q.coeff i).natDegree ≤ N := by
    have := hN i
    rwa [← hq, coeff_map, coe_mapRingHom,
      natDegree_map_eq_of_injective Subtype.val_injective] at this
  let q₀ := q.map (mapRingHom (φ : R →+* k₀))
  have hq₀m : q₀.Monic := hqm.map _
  have hq₀n : q₀.natDegree = n := (hqm.natDegree_map _).trans hqn
  have hq₀N (i : ℕ) : (q₀.coeff i).natDegree ≤ N := by
    rw [coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (hqN i)
  have hn : n ≠ 0 := fun h ↦
    hp.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hm h]; exact isUnit_one)
  refine (hq₀m.irreducible_iff_natDegree').mpr ⟨fun h ↦ hn ?_, fun f g hf hg hfg hmem ↦ ?_⟩
  · rw [← hq₀n, h, natDegree_one]
  · rw [Finset.mem_Ioc, hq₀n] at hmem
    have hdeg : f.natDegree + g.natDegree = n := by
      rw [← hf.natDegree_mul hg, hfg, hq₀n]
    have hb : 0 < g.natDegree ∧ g.natDegree < n := by omega
    have hne : f * g ≠ 0 := (hf.mul hg).ne_zero
    have h1 := eq_genPoly hf (natDegree_coeff_le_of_mul hne (by rwa [hfg]))
    have h2 := eq_genPoly hg (natDegree_coeff_le_of_mul (mul_comm f g ▸ hne)
      (by rwa [mul_comm, hfg]))
    have h3 : f.natDegree = n - g.natDegree := by omega
    rw [h3] at h1
    obtain ⟨s, hs⟩ : ∃ s, f = genPoly (n - g.natDegree) N s := ⟨_, h1⟩
    obtain ⟨t, ht⟩ : ∃ t, g = genPoly g.natDegree N t := ⟨_, h2⟩
    exact hFs ⟨g.natDegree, by omega⟩ hb R (fun x hx ↦ hR (Set.mem_biUnion hb hx)) φ q hq s t
      ((congrArg₂ (· * ·) hs ht).symm.trans hfg)

end SectionConjecture.Standard.LineDescent
