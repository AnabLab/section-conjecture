import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Weighted degrees and minimal polynomials

The norm of a section in §8 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`08-cut.tex`, lines 63–87) is replaced by the constant coefficient of its minimal polynomial over
the coordinates of the projection. A monic factor of a polynomial in one more variable `Y` which is
bounded for the weights `ω`, with weight `M` for `Y`, is again bounded
(`weight_le_of_monic_mul`). The degree of the minimal polynomial is bounded by the degrees of
generators of a field containing the section (`natDegree_minpoly_le`). Together these bound the
weights of the constant coefficient (`exists_dvd_of_monic`).
-/

open Polynomial

namespace SectionConjecture.Phase2.FiniteProjection

section Weight

variable {K ι : Type} [Field K] (ω : ι → ℕ) (M : ℕ)

omit [Field K] in
/-- Scaling each variable by a power of `T` multiplies a monomial by `T` to its weighted degree. -/
private theorem prod_mul_pow {A : Type*} [CommSemiring A] (g : ι → A) (T : A) (a : ι →₀ ℕ) :
    (a.prod fun i e => (g i * T ^ ω i) ^ e) =
      (a.prod fun i e => g i ^ e) * T ^ Finsupp.weight ω a := by
  simp only [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, _root_.mul_pow,
    Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, smul_eq_mul, mul_comm (ω _)]

/-- Scaling the outer variable by `T ^ M` adds `j * M` to the weight of its `j`th power. -/
private theorem mul_pow_pow {A : Type*} [CommSemiring A] (y T : A) (j : ℕ) :
    (y * T ^ M) ^ j = y ^ j * T ^ (j * M) := by
  rw [_root_.mul_pow, ← pow_mul, mul_comm M]

/-- The action of the grading with weights `ω` for the variables and `M` for the outer variable. -/
noncomputable def weightHom : (MvPolynomial ι K)[X] →+* (MvPolynomial ι K)[X][X] :=
  eval₂RingHom (MvPolynomial.aeval (R := K) fun i =>
    (C (C (MvPolynomial.X i)) * X ^ ω i : (MvPolynomial ι K)[X][X])).toRingHom (C X * X ^ M)

/-- A monomial is multiplied by the power of the new variable given by its weight. -/
theorem weightHom_monomial (j : ℕ) (a : ι →₀ ℕ) (c : K) :
    weightHom ω M (monomial j (MvPolynomial.monomial a c)) =
      C (monomial j (MvPolynomial.monomial a c)) * X ^ (Finsupp.weight ω a + j * M) := by
  rw [weightHom, coe_eval₂RingHom, eval₂_monomial]
  change MvPolynomial.aeval _ _ * _ = _
  rw [MvPolynomial.aeval_monomial]
  have h1 := mul_pow_pow M (C X : (MvPolynomial ι K)[X][X]) X j
  erw [prod_mul_pow, h1]
  rw [MvPolynomial.monomial_eq,
    ← C_mul_X_pow_eq_monomial, pow_add, map_mul, map_pow, map_mul, map_mul]
  have h : C (C (a.prod fun i e => (MvPolynomial.X i : MvPolynomial ι K) ^ e)) =
      a.prod fun i e => (C (C (MvPolynomial.X i)) : (MvPolynomial ι K)[X][X]) ^ e := by
    simp only [Finsupp.prod, map_prod, map_pow]
  rw [h]
  change C (C (MvPolynomial.C c)) * _ * _ = _
  ring

/-- The coefficients of a polynomial can be read off from its image under `weightHom`. -/
theorem coeff_weightHom (p : (MvPolynomial ι K)[X]) (j : ℕ) (a : ι →₀ ℕ) :
    (((weightHom ω M p).coeff (Finsupp.weight ω a + j * M)).coeff j).coeff a =
      (p.coeff j).coeff a := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp, hq]
  | monomial i s =>
    induction s using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp, hq]
    | monomial b c =>
      rw [weightHom_monomial, coeff_C_mul, coeff_X_pow]
      by_cases hj : i = j
      · subst hj
        by_cases hb : b = a
        · subst hb
          simp
        · split_ifs <;> simp [MvPolynomial.coeff_monomial, hb]
      · split_ifs <;> simp [coeff_monomial, hj]

/-- A bound for the weights bounds the degree in the grading variable. -/
theorem natDegree_weightHom_le {p : (MvPolynomial ι K)[X]} {B : ℕ}
    (hp : ∀ j, ∀ a ∈ (p.coeff j).support, Finsupp.weight ω a + j * M ≤ B) :
    (weightHom ω M p).natDegree ≤ B := by
  rw [p.as_sum_support, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  rw [(p.coeff j).as_sum, map_sum, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
  rw [weightHom_monomial]
  exact (natDegree_C_mul_X_pow_le _ _).trans (hp j a ha)

variable {ω M}

/-- The degree in the grading variable bounds the weights. -/
theorem le_natDegree_weightHom {p : (MvPolynomial ι K)[X]} {j : ℕ} {a : ι →₀ ℕ}
    (h : a ∈ (p.coeff j).support) :
    Finsupp.weight ω a + j * M ≤ (weightHom ω M p).natDegree := by
  refine le_natDegree_of_ne_zero fun h0 => MvPolynomial.mem_support_iff.mp h ?_
  rw [← coeff_weightHom ω M, h0]
  simp

/-- The weight of a monic polynomial is at least that of its leading term. -/
theorem le_natDegree_weightHom_of_monic {p : (MvPolynomial ι K)[X]} (hp : p.Monic) :
    p.natDegree * M ≤ (weightHom ω M p).natDegree := by
  classical
  simpa using le_natDegree_weightHom (ω := ω) (M := M) (p := p) (j := p.natDegree) (a := 0)
    (by rw [hp.coeff_natDegree]; simp)

/-- The image of a monic polynomial is not zero. -/
theorem weightHom_ne_zero {p : (MvPolynomial ι K)[X]} (hp : p.Monic) : weightHom ω M p ≠ 0 := by
  classical
  intro h
  have := coeff_weightHom ω M p p.natDegree 0
  rw [h, hp.coeff_natDegree] at this
  simp at this

/-- Monic factors of a polynomial which is bounded for the weights are bounded. -/
theorem weight_le_of_monic_mul {p q : (MvPolynomial ι K)[X]} (hp : p.Monic) (hq : q.Monic)
    (h : ∀ j, ∀ a ∈ ((p * q).coeff j).support,
      Finsupp.weight ω a + j * M ≤ (p * q).natDegree * M) :
    ∀ a ∈ (p.coeff 0).support, Finsupp.weight ω a ≤ p.natDegree * M := by
  intro a ha
  have h1 := natDegree_weightHom_le ω M h
  rw [map_mul, natDegree_mul (weightHom_ne_zero hp) (weightHom_ne_zero hq),
    hp.natDegree_mul hq, add_mul] at h1
  have h2 := le_natDegree_weightHom_of_monic (ω := ω) (M := M) hq
  have h3 := le_natDegree_weightHom (ω := ω) (M := M) ha
  omega

end Weight

section Degree

open IntermediateField

/-- Finitely many elements of degree at most `U` generate an extension of bounded degree. -/
theorem finrank_adjoin_range_le {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
    (u : ι → E) {U : ℕ} (hu : ∀ i, IsIntegral F (u i)) (hU : ∀ i, (minpoly F (u i)).natDegree ≤ U) :
    FiniteDimensional F (adjoin F (Set.range u)) ∧
      Module.finrank F (adjoin F (Set.range u)) ≤ U ^ Fintype.card ι := by
  classical
  have key (s : Finset ι) : FiniteDimensional F (adjoin F (u '' s)) ∧
      Module.finrank F (adjoin F (u '' s)) ≤ U ^ s.card := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, adjoin_empty]
      exact ⟨inferInstance, by simp⟩
    | insert i s hi ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 := adjoin.finiteDimensional (hu i)
      have h4 : adjoin F (u '' (insert i s : Finset ι)) = F⟮u i⟯ ⊔ adjoin F (u '' s) := by
        rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, adjoin_union]
      rw [h4]
      refine ⟨inferInstance, (finrank_sup_le _ _).trans ?_⟩
      rw [adjoin.finrank (hu i), Finset.card_insert_of_notMem hi, pow_succ']
      exact Nat.mul_le_mul (hU i) h2
  have := key Finset.univ
  rwa [Finset.coe_univ, Set.image_univ, Finset.card_univ] at this

/-- An element which is a quotient of polynomials in elements of bounded degree has bounded
degree over a normal domain. -/
theorem natDegree_minpoly_le {K S W ι : Type} [Field K] [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] [CommRing W] [IsDomain W] [Algebra K S] [Algebra S W] [Algebra K W]
    [IsScalarTower K S W] [FaithfulSMul S W] [Fintype ι] (u : ι → W) {U : ℕ}
    (hu : ∀ i, ∃ g : S[X], g ≠ 0 ∧ g.natDegree ≤ U ∧ aeval (u i) g = 0) {h : W}
    (hh : IsIntegral S h) (A N : MvPolynomial ι K) (hN : MvPolynomial.aeval u N ≠ 0)
    (hAN : MvPolynomial.aeval u A = h * MvPolynomial.aeval u N) :
    (minpoly S h).natDegree ≤ U ^ Fintype.card ι := by
  let F := FractionRing S
  let E := FractionRing W
  let _ : Algebra F E := FractionRing.liftAlgebra S E
  have : IsScalarTower S F E := FractionRing.isScalarTower_liftAlgebra S E
  let v (i : ι) : E := algebraMap W E (u i)
  have hv (i : ι) : IsIntegral F (v i) ∧ (minpoly F (v i)).natDegree ≤ U := by
    obtain ⟨g, hg0, hgU, hg⟩ := hu i
    have h1 : g.map (algebraMap S F) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (IsFractionRing.injective S F)).mpr hg0
    have h2 : aeval (v i) (g.map (algebraMap S F)) = 0 := by
      rw [aeval_map_algebraMap, aeval_algebraMap_apply, hg, map_zero]
    exact ⟨isAlgebraic_iff_isIntegral.mp ⟨_, h1, h2⟩,
      (natDegree_le_of_dvd (minpoly.dvd F _ h2) h1).trans (natDegree_map_le.trans hgU)⟩
  obtain ⟨hfin, hrank⟩ := finrank_adjoin_range_le v (fun i => (hv i).1) fun i => (hv i).2
  have hmem (P : MvPolynomial ι K) :
      algebraMap W E (MvPolynomial.aeval u P) ∈ adjoin F (Set.range v) := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply K S W,
        ← IsScalarTower.algebraMap_apply S W E, IsScalarTower.algebraMap_apply S F E]
      exact _root_.algebraMap_mem _ _
    | add p q hp hq =>
      rw [map_add, map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X]
      exact mul_mem hp (subset_adjoin F _ ⟨i, rfl⟩)
  have hhm : algebraMap W E h ∈ adjoin F (Set.range v) := by
    have h1 : algebraMap W E (MvPolynomial.aeval u N) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W E)).mpr hN
    have h2 := congrArg (algebraMap W E) hAN
    rw [map_mul] at h2
    rw [← mul_div_cancel_right₀ (algebraMap W E h) h1, ← h2]
    exact div_mem (hmem A) (hmem N)
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions F E hh
  have h2 : (minpoly S h).natDegree = (minpoly F (algebraMap W E h)).natDegree := by
    rw [h1, (minpoly.monic hh).natDegree_map]
  have h3 : minpoly F (algebraMap W E h) =
      minpoly F (⟨algebraMap W E h, hhm⟩ : adjoin F (Set.range v)) :=
    minpoly.algHom_eq (adjoin F (Set.range v)).val Subtype.val_injective ⟨_, hhm⟩
  rw [h2, h3]
  exact (minpoly.natDegree_le _).trans hrank

end Degree

/-- A nonzero element `h` with a monic equation of bounded weights divides a nonzero polynomial with
weights bounded in terms of the degree of `h`. -/
theorem exists_dvd_of_monic {K ι : Type} [Field K] {W : Type} [CommRing W] [IsDomain W]
    [Algebra (MvPolynomial ι K) W] [FaithfulSMul (MvPolynomial ι K) W] {h : W}
    (hh0 : h ≠ 0) {H : (MvPolynomial ι K)[X]} (hH : H.Monic) (hHh : aeval h H = 0) {τ : Type}
    (ω : τ → ι → ℕ) (M : τ → ℕ)
    (hω : ∀ l j, ∀ a ∈ (H.coeff j).support,
      Finsupp.weight (ω l) a + j * M l ≤ H.natDegree * M l) {U : ℕ}
    (hU : (minpoly (MvPolynomial ι K) h).natDegree ≤ U) :
    ∃ P : MvPolynomial ι K, P ≠ 0 ∧
      (∀ a ∈ P.support, ∀ l, Finsupp.weight (ω l) a ≤ U * M l) ∧ h ∣ algebraMap _ W P := by
  have hi : IsIntegral (MvPolynomial ι K) h := ⟨H, hH, hHh⟩
  set p := minpoly (MvPolynomial ι K) h with hp
  have hpm : p.Monic := minpoly.monic hi
  obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd hi hHh
  have hqm : q.Monic := hpm.of_mul_monic_left hH
  have h0 : p.coeff 0 ≠ 0 := fun h0 => by
    obtain ⟨r, hr⟩ := X_dvd_iff.mpr h0
    have h1 : h * aeval h r = 0 := by
      have := minpoly.aeval (MvPolynomial ι K) h
      rwa [← hp, hr, map_mul, aeval_X] at this
    rcases (minpoly.irreducible hi).isUnit_or_isUnit hr with h2 | h2
    · exact not_isUnit_X h2
    · exact (h2.map (aeval h)).ne_zero ((mul_eq_zero.mp h1).resolve_left hh0)
  refine ⟨p.coeff 0, h0, fun a ha l => ?_, ?_⟩
  · exact (weight_le_of_monic_mul hpm hqm (hω l) a ha).trans (Nat.mul_le_mul_right _ hU)
  · have hr : (p.map (algebraMap _ W)).IsRoot h := by
      rw [Polynomial.IsRoot, eval_map_algebraMap]
      exact minpoly.aeval _ h
    simpa only [coeff_map] using hr.dvd_coeff_zero

end SectionConjecture.Phase2.FiniteProjection
