import SectionConjecture.Phase2.FiniteProjection.Degree
import SectionConjecture.Phase2.FiniteProjection.MinimalPolynomial
import SectionConjecture.Phase2.MinimalProducts.Primes

/-!
# Monic relations of bounded degree

Let `p` be a homogeneous prime ideal which is minimal over equations of degree at most `D`, and let
`t` be linear forms which define a finite projection of its cone onto affine space. Each form `P`
outside `p` satisfies a monic equation over the polynomials in `t`, homogeneous for the weight
`deg P` of `P`, whose degree is bounded in terms of `D` and the number of variables, and whose
constant coefficient is not zero (`exists_monic_relation`). This is the elementary substitute for
the bounded geometric degrees in §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`05-minimal.tex`).
-/

open MvPolynomial OAI.RingTheory.Dimension

namespace SectionConjecture.Phase2.MinimalProducts

open FiniteProjection

variable {k σ : Type} [Field k]

/-- The zero locus of `p` is cut out by its elements of degree at most `D`. -/
def CutBy (D : ℕ) (p : Ideal (MvPolynomial σ k)) : Prop :=
  ∀ v : σ → k, (∀ P ∈ p, P.totalDegree ≤ D → eval v P = 0) → v ∈ zeroLocus k p

/-- An ideal cut out by equations of degree at most `D` is cut out in every larger degree. -/
theorem CutBy.mono {D D' : ℕ} (h : D ≤ D') {p : Ideal (MvPolynomial σ k)} (hp : CutBy D p) :
    CutBy D' p :=
  fun v hv => hp v fun P hP hd => hv P hP (hd.trans h)

/-- The prime `p` is minimal over its elements of degree at most `D`. -/
def MinOver (D : ℕ) (p : Ideal (MvPolynomial σ k)) : Prop :=
  (Ideal.span (Set.range fun P : {P // P ∈ p ∧ P.totalDegree ≤ D} => P.1)).IsMinimalPrime p

variable [Fintype σ] [IsAlgClosed k]

/-- A prime ideal cut out in degree `D` is a minimal prime over its elements of degree at
most `D`. -/
theorem CutBy.minOver {D : ℕ} {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime]
    (h : CutBy D p) : MinOver D p := by
  set J := Ideal.span (Set.range fun P : {P // P ∈ p ∧ P.totalDegree ≤ D} => P.1)
  have hJ : J ≤ p := Ideal.span_le.mpr (by rintro _ ⟨P, rfl⟩; exact P.2.1)
  refine ⟨⟨hp, hJ⟩, fun q ⟨hq, hJq⟩ _ => ?_⟩
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) q, ← IsPrime.vanishingIdeal_zeroLocus (K := k) p]
  refine vanishingIdeal_anti_mono fun v hv => h v fun P hP hd => ?_
  exact hv P (hJq (Ideal.subset_span ⟨⟨P, hP, hd⟩, rfl⟩))

/-- The bound for the degree of the relations. -/
def relDeg (n D : ℕ) : ℕ := (relationBound n D n + 1) ^ n

/-- A nonzero relation of each coordinate over the linear forms. -/
theorem exists_coordinate_relation {D r : ℕ} {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime]
    (hh : IsHom p) (hD : MinOver D p) (hr : p.height + r = Fintype.card σ) (hr0 : 0 < r)
    (t : Fin r → σ → k) (j : σ) :
    ∃ g : Polynomial (MvPolynomial (Fin r) k), g ≠ 0 ∧
      g.natDegree ≤ relationBound (Fintype.card σ) D (r - 1) ∧
      Polynomial.eval₂ (projHom p t).toRingHom (Ideal.Quotient.mk p (X j)) g = 0 := by
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  let l : Fin (d + 2) → MvPolynomial σ k := Fin.cons (X j) fun i => lin (t i)
  obtain ⟨N, hN, G, hG, hG0, hGp⟩ := exists_relation (D := D) (d := d) (fun P => P.2.2) p
    hD hh hr.ge (l := l)
    (Fin.cases (isHomogeneous_X _ _) fun i => isHomogeneous_lin _)
  refine ⟨finSuccEquiv k (d + 1) G, by simpa using hG0, ?_, ?_⟩
  · rw [natDegree_finSuccEquiv]
    exact ((degreeOf_le_totalDegree _ _).trans hG.totalDegree_le).trans hN
  · rw [← Ideal.Quotient.eq_zero_iff_mem.mpr hGp]
    have : (Polynomial.eval₂RingHom (projHom p t).toRingHom (Ideal.Quotient.mk p (X j))).comp
        (finSuccEquiv k (d + 1)).toRingEquiv.toRingHom =
        (Ideal.Quotient.mk p).comp (aeval l).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
      · simp [projHom, finSuccEquiv_apply]
        rfl
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [l, finSuccEquiv_X_zero]
        · simp [l, finSuccEquiv_X_succ, projHom]
    exact congrArg (fun f : MvPolynomial (Fin (d + 2)) k →+* _ => f G) this

omit [IsAlgClosed k] in
/-- The minimal polynomial of the image `h` of a form in an integral extension `W` of the
polynomials in linear forms has bounded degree and is homogeneous. -/
theorem monic_relation_aux {r e U : ℕ} {W : Type} [CommRing W] [IsDomain W] [Algebra k W]
    (π : MvPolynomial σ k →ₐ[k] W) (φ : MvPolynomial (Fin r) k →ₐ[k] W)
    (hh : ∀ P, π P = 0 → ∀ n, π (homogeneousComponent n P) = 0) (t : Fin r → σ → k)
    (hφ : ∀ Q, φ Q = π (aeval (fun i => lin (t i)) Q))
    (hi : φ.toRingHom.IsIntegral) (hj : Function.Injective φ)
    (hu : ∀ j, ∃ g : Polynomial (MvPolynomial (Fin r) k), g ≠ 0 ∧ g.natDegree ≤ U ∧
      Polynomial.eval₂ φ.toRingHom (π (X j)) g = 0)
    {P : MvPolynomial σ k} (hP : P.IsHomogeneous e) (hPp : π P ≠ 0) :
    ∃ c : Polynomial (MvPolynomial (Fin r) k), c.Monic ∧
      c.natDegree ≤ U ^ Fintype.card σ ∧ c.coeff 0 ≠ 0 ∧
      (∀ i ≤ c.natDegree, (c.coeff i).IsHomogeneous (e * (c.natDegree - i))) ∧
      π (∑ i ∈ Finset.range (c.natDegree + 1),
        aeval (fun i => lin (t i)) (c.coeff i) * P ^ i) = 0 := by
  let _ := φ.toRingHom.toAlgebra
  have hint : Algebra.IsIntegral (MvPolynomial (Fin r) k) W := ⟨hi⟩
  have : FaithfulSMul (MvPolynomial (Fin r) k) W :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hj
  have : IsScalarTower k (MvPolynomial (Fin r) k) W :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  set h := π P with hhdef
  have hint' : IsIntegral (MvPolynomial (Fin r) k) h := hint.isIntegral h
  set c := minpoly (MvPolynomial (Fin r) k) h with hc
  have hcm : c.Monic := minpoly.monic hint'
  have huP : MvPolynomial.aeval (fun j => π (X j)) P = π P := by
    have : aeval (fun j => π (X j)) = π := by
      ext j
      simp
    rw [this]
  have hdeg : c.natDegree ≤ U ^ Fintype.card σ :=
    natDegree_minpoly_le (K := k) (fun j => π (X j)) (fun j => hu j) hint' P 1 (by simp)
      (by rw [huP, map_one, mul_one])
  -- the polynomial and its evaluations
  have heval (f : Polynomial (MvPolynomial (Fin r) k)) (N : ℕ) (hN : f.natDegree ≤ N) :
      Polynomial.aeval h f =
        π (∑ i ∈ Finset.range (N + 1), aeval (fun i => lin (t i)) (f.coeff i) * P ^ i) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ← hφ]
    rfl
  have hmem : π (∑ i ∈ Finset.range (c.natDegree + 1),
      aeval (fun i => lin (t i)) (c.coeff i) * P ^ i) = 0 := by
    rw [← heval c _ le_rfl]
    exact minpoly.aeval _ _
  -- the weighted homogeneous part
  set N := c.natDegree with hN
  let c' : Polynomial (MvPolynomial (Fin r) k) := ∑ i ∈ Finset.range (N + 1),
    Polynomial.monomial i (homogeneousComponent (e * (N - i)) (c.coeff i))
  have hc' (i : ℕ) : c'.coeff i =
      if i ≤ N then homogeneousComponent (e * (N - i)) (c.coeff i) else 0 := by
    simp [c', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have hc'N : c'.coeff N = 1 := by
    rw [hc', ite_eq_left le_rfl, Nat.sub_self, mul_zero, hcm.coeff_natDegree]
    simp
  have hc'd : c'.natDegree ≤ N := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [hc', ite_eq_right (by omega)]
  have hc'm : c'.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one N hc'd hc'N
  have hroot : Polynomial.aeval h c' = 0 := by
    rw [heval c' N hc'd]
    convert hh _ hmem (e * N) using 2
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hc', ite_eq_left hiN, mul_comm (aeval (R := k) (fun i => lin (t i)) (c.coeff i)),
      show e * N = e * i + e * (N - i) by rw [← mul_add, Nat.add_sub_cancel' hiN],
      homogeneousComponent_mul_left (hP.pow i),
      Masser.Hilbert.homogeneousComponent_aeval (fun i => lin (t i))
        (fun i => isHomogeneous_lin _), mul_comm]
  have hcc : c' = c := (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hcm hc'm
    (minpoly.isIntegrallyClosed_dvd hint' hroot) hc'd)
  refine ⟨c, hcm, hdeg, ?_, fun i hi => ?_, hmem⟩
  · intro hc0
    obtain ⟨f, hf⟩ := Polynomial.X_dvd_iff.mpr hc0
    have h1 : h * Polynomial.aeval h f = 0 := by
      have := minpoly.aeval (MvPolynomial (Fin r) k) h
      rwa [← hc, hf, map_mul, Polynomial.aeval_X] at this
    rcases (minpoly.irreducible hint').isUnit_or_isUnit hf with h2 | h2
    · exact Polynomial.not_isUnit_X h2
    · exact (h2.map (Polynomial.aeval h)).ne_zero ((mul_eq_zero.mp h1).resolve_left hPp)
  · have h1 := hc' i
    rw [ite_eq_left hi, hcc] at h1
    exact h1 ▸ homogeneousComponent_isHomogeneous (e * (N - i)) (c.coeff i)

/-- **Monic relations.** Over a finite projection `t`, a form `P` of degree `e` outside `p`
satisfies a monic equation of bounded degree, homogeneous for the weight `e` of `P`, with nonzero
constant coefficient. -/
theorem exists_monic_relation {D r e : ℕ} {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime]
    (hh : IsHom p) (hD : MinOver D p) (hr : p.height + r = Fintype.card σ) (hr0 : 0 < r)
    {t : Fin r → σ → k} (ht : NoZero p t) {P : MvPolynomial σ k} (hP : P.IsHomogeneous e)
    (hPp : P ∉ p) :
    ∃ c : Polynomial (MvPolynomial (Fin r) k), c.Monic ∧
      c.natDegree ≤ relDeg (Fintype.card σ) D ∧ c.coeff 0 ≠ 0 ∧
      (∀ i ≤ c.natDegree, (c.coeff i).IsHomogeneous (e * (c.natDegree - i))) ∧
      ∑ i ∈ Finset.range (c.natDegree + 1), aeval (fun i => lin (t i)) (c.coeff i) * P ^ i ∈ p := by
  have hrn : r ≤ Fintype.card σ := by
    have : (r : ℕ∞) ≤ Fintype.card σ := hr ▸ le_add_self
    exact_mod_cast this
  have hz {Q : MvPolynomial σ k} : Ideal.Quotient.mkₐ k p Q = 0 ↔ Q ∈ p :=
    Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := monic_relation_aux (U := relationBound (Fintype.card σ) D
    (Fintype.card σ) + 1) (Ideal.Quotient.mkₐ k p) (projHom p t)
    (fun P hP n => hz.mpr (hh P (hz.mp hP) n)) t (fun _ => rfl) (projHom_isIntegral hh ht)
    (projHom_injective hh hr ht) (fun j => by
      obtain ⟨g, hg0, hg, hgj⟩ := exists_coordinate_relation hh hD hr hr0 t j
      refine ⟨g, hg0, hg.trans (le_trans ?_ (Nat.le_succ _)), hgj⟩
      unfold relationBound relationExp
      have : r - 1 ≤ Fintype.card σ := by omega
      gcongr
      omega) hP fun h => hPp (hz.mp h)
  exact ⟨c, h1, h2, h3, h4, hz.mp h5⟩

end SectionConjecture.Phase2.MinimalProducts
