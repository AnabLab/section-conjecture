import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import SectionConjecture.Phase2.FiniteProjection.MinimalPolynomial
import SectionConjecture.Phase2.FiniteProjection.Product
import StacksFrontier.FieldTheory.PBasisDifferentials

/-!
# The norm of a section

Let `φ l` be the formal parameters given by finite projections of the cones `V l`, defined over
`K`. A quotient `A / N` of forms over `K` in the coordinates of all factors, of difference of
multidegrees `M`, which is integral over the coordinates of the product, expands to a power series
`h`. We show that `h` divides a nonzero polynomial over `K` in the coordinates of the projections
of degree at most `U M l` in block `l`, where `U` depends only on the degrees of the projections
(`exists_norm`). This replaces the norm in §8 of *The Abelian Zilber–Pink Conjecture* (24 September
2026, `08-cut.tex`, lines 63–87): the polynomial is the constant coefficient of the minimal
polynomial of `h`.
-/

open MvPolynomial

namespace SectionConjecture.Phase2.FiniteProjection

section Integral

/-- Transitivity of integrality for a ring map with integral values. -/
theorem isIntegral_of_isIntegralElem {R B P : Type*} [CommRing R] [CommRing B] [CommRing P]
    [Algebra R B] (f : P →+* B) (hf : ∀ x, IsIntegral R (f x)) {b : B}
    (hb : f.IsIntegralElem b) : IsIntegral R b := by
  obtain ⟨p, hp, hp0⟩ := hb
  let f' : P →+* integralClosure R B := f.codRestrict (integralClosure R B) hf
  have h1 : IsIntegral (integralClosure R B) b := by
    refine ⟨p.map f', hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp0
  exact isIntegral_trans b h1

/-- A root of a monic equation with integral coefficients is integral. -/
theorem isIntegral_of_pow_add_sum {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {b : B}
    {e : ℕ} (c : Fin e → B) (hc : ∀ j, IsIntegral R (c j))
    (h : b ^ e + ∑ j, c j * b ^ (j : ℕ) = 0) : IsIntegral R b := by
  let c' (j : Fin e) : integralClosure R B := ⟨c j, hc j⟩
  refine isIntegral_of_isIntegralElem (integralClosure R B).val.toRingHom (fun x => x.2)
    ⟨Polynomial.X ^ e + ∑ j : Fin e, Polynomial.C (c' j) * Polynomial.X ^ (j : ℕ),
      Polynomial.monic_X_pow_add ?_, ?_⟩
  · refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff ?_).mpr fun j _ => ?_)
    · exact WithBot.bot_lt_coe e
    · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast j.2)
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, ← h]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rfl

end Integral

variable {K : Type} [Field K] {t : ℕ} {d : Fin t → ℕ}

/-- The weights which count the variables of block `l`. -/
def blockWeight (d : Fin t → ℕ) (l : Fin t) (i : (l : Fin t) × Fin (d l)) : ℕ :=
  if i.1 = l then 1 else 0

/-- The weight of a multi-index is its total degree in block `l`. -/
theorem weight_blockWeight (l : Fin t) (a : (l : Fin t) × Fin (d l) →₀ ℕ) :
    Finsupp.weight (blockWeight d l) a = ∑ j, a ⟨l, j⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sigma,
    Finset.sum_eq_single l (fun m _ hm => by simp [blockWeight, hm]) (by simp)]
  simp [blockWeight]

/-- The multigraded algebra whose coefficient in grading degree `B` has degree at most `B l` in
block `l`. It records the block degree filtrations using one new grading variable per block. -/
def rees (K : Type) [Field K] (d : Fin t → ℕ) :
    Subalgebra K (MvPolynomial (Fin t) (MvPolynomial ((l : Fin t) × Fin (d l)) K)) where
  carrier := {g | ∀ B, ∀ a ∈ (g.coeff B).support, ∀ l, Finsupp.weight (blockWeight d l) a ≤ B l}
  mul_mem' := by
    classical
    intro f g hf hg B a ha l
    rw [coeff_mul] at ha
    obtain ⟨⟨p, q⟩, hpq, h⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hpq, map_add]
    exact add_le_add (hf p b hb l) (hg q c hc l)
  add_mem' := by
    classical
    intro f g hf hg B a ha l
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
    rcases Finset.mem_union.mp (support_add ha) with h | h
    · exact hf B a h l
    · exact hg B a h l
  algebraMap_mem' := by
    classical
    intro c B a ha l
    change a ∈ ((C (C c)).coeff B).support at ha
    rw [coeff_C] at ha
    split_ifs at ha
    · rw [mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · simp [← h]
      · exact (ha rfl).elim
    · simp at ha

/-- The grading variables lie in the Rees algebra. -/
theorem X_mem_rees (l : Fin t) : X l ∈ rees K d := by
  classical
  intro B a ha m
  rw [coeff_X] at ha
  split_ifs at ha
  · rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h
    · simp [← h]
    · exact (ha rfl).elim
  · simp at ha

/-- The products of a grading variable and a variable of its block lie in the Rees algebra. -/
theorem X_mul_C_X_mem_rees (l : Fin t) (i : Fin (d l)) :
    X l * C (X ⟨l, i⟩) ∈ rees K d := by
  classical
  intro B a ha m
  rw [mul_comm, coeff_C_mul, coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [mul_one, support_X, Finset.mem_singleton] at ha
    subst ha
    rw [Finsupp.weight_single]
    by_cases hm : l = m
    · subst hm
      simp [blockWeight]
    · simp [blockWeight, hm]
  · simp at ha

/-- The map from the Rees algebra given by a map of the coefficients. -/
noncomputable def reesHom {W : Type} [CommRing W] [Algebra K W]
    (η : MvPolynomial ((l : Fin t) × Fin (d l)) K →ₐ[K] W) : rees K d →+* MvPolynomial (Fin t) W :=
  (map η.toRingHom).comp (rees K d).val.toRingHom

/-- The image of a grading variable. -/
theorem reesHom_X {W : Type} [CommRing W] [Algebra K W]
    (η : MvPolynomial ((l : Fin t) × Fin (d l)) K →ₐ[K] W) (l : Fin t) :
    reesHom η ⟨X l, X_mem_rees l⟩ = X l :=
  map_X _ _

/-- The image of a variable multiplied by its grading variable. -/
theorem reesHom_X_mul_C_X {W : Type} [CommRing W] [Algebra K W]
    (η : MvPolynomial ((l : Fin t) × Fin (d l)) K →ₐ[K] W) (l : Fin t) (i : Fin (d l)) :
    reesHom η (⟨_, X_mul_C_X_mem_rees (K := K) l i⟩ : rees K d) = X l * C (η (X ⟨l, i⟩)) := by
  change map η.toRingHom (X l * C (X ⟨l, i⟩)) = _
  rw [map_mul, map_X, map_C]
  rfl

/-- A graded monic equation over the Rees algebra gives a monic equation of bounded weights. -/
theorem exists_monic_of_isIntegral {W : Type} [CommRing W] [Algebra K W]
    (η : MvPolynomial ((l : Fin t) × Fin (d l)) K →ₐ[K] W) (M : Fin t → ℕ) (h : W)
    (hi : RingHom.IsIntegralElem (R := rees K d) (reesHom η)
      ((∏ l, X l ^ M l) * C h : MvPolynomial (Fin t) W)) :
    ∃ H : Polynomial (MvPolynomial ((l : Fin t) × Fin (d l)) K), H.Monic ∧
      Polynomial.eval₂ η.toRingHom h H = 0 ∧
      ∀ l j, ∀ a ∈ (H.coeff j).support,
        Finsupp.weight (blockWeight d l) a + j * M l ≤ H.natDegree * M l := by
  classical
  obtain ⟨p, hp, hp0⟩ := hi
  let m : Fin t →₀ ℕ := Finsupp.equivFunOnFinite.symm M
  have hm (j : ℕ) : ((∏ l, X l ^ M l) * C h : MvPolynomial (Fin t) W) ^ j =
      monomial (j • m) (h ^ j) := by
    have : ((∏ l, X l ^ M l) * C h : MvPolynomial (Fin t) W) = monomial m h := by
      rw [monomial_eq, mul_comm, Finsupp.prod_fintype _ _ (by simp)]
      rfl
    rw [this, monomial_pow]
  set E := p.natDegree with hE
  let s (j : ℕ) := (p.coeff j).1.coeff ((E - j) • m)
  let H : Polynomial (MvPolynomial ((l : Fin t) × Fin (d l)) K) :=
    ∑ j ∈ Finset.range (E + 1), Polynomial.monomial j (s j)
  have hH (j : ℕ) : H.coeff j = if j ≤ E then s j else 0 := by
    simp [H, Polynomial.coeff_monomial]
  have hHE : H.coeff E = 1 := by
    rw [hH, ite_eq_left le_rfl]
    simp only [s, hE, hp.coeff_natDegree, Nat.sub_self, zero_smul]
    exact AddMonoidAlgebra.coeff_one_zero
  have hdeg : H.natDegree ≤ E :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [hH, ite_eq_right (by omega)]
  have hdeg' : H.natDegree = E := le_antisymm hdeg
    (Polynomial.le_natDegree_of_ne_zero (by rw [hHE]; exact one_ne_zero))
  refine ⟨H, Polynomial.monic_of_natDegree_le_of_coeff_eq_one E hdeg hHE, ?_, ?_⟩
  · have h1 := congrArg (fun f => f.coeff (E • m)) hp0
    simp only [Polynomial.eval₂_eq_sum_range, coeff_sum, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at h1
    rw [Polynomial.eval₂_finsetSum, ← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjE : j ≤ E := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2 : E • m = (E - j) • m + j • m := by rw [← add_smul, Nat.sub_add_cancel hjE]
    rw [Polynomial.eval₂_monomial, hm, h2, coeff_mul_monomial]
    congr 1
  · intro l j a ha
    rw [hH] at ha
    split_ifs at ha with hj
    · rw [hdeg']
      have h1 := (p.coeff j).2 _ a ha l
      have h2 : ((E - j) • m) l = (E - j) * M l := rfl
      rw [h2] at h1
      calc _ ≤ (E - j) * M l + j * M l := by gcongr
        _ = E * M l := by rw [← add_mul, Nat.sub_add_cancel hj]
    · simp at ha

/-- The Taylor expansion of a polynomial as a power series. -/
theorem coe_bind₁_X_add_C {k τ : Type} [Field k] (c : τ → k) (P : MvPolynomial τ k) :
    (bind₁ (fun j => X j + C (c j)) P : MvPowerSeries τ k) =
      aeval (fun j => MvPowerSeries.C (c j) + MvPowerSeries.X j : τ → MvPowerSeries τ k) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [bind₁_C_right, coe_C, aeval_C]
    rfl
  | add P P' h1 h2 => simp only [map_add, coe_add, h1, h2]
  | mul_X P j h1 =>
    rw [map_mul, map_mul, coe_mul, h1, bind₁_X_right, coe_add, coe_X, coe_C, aeval_X, add_comm]

section Chart

variable {k σ : Type} [Field k] [Algebra K k] [Fintype σ]
  {V : Fin t → Set (σ → k)} {v : Fin t → σ → k} {L : (l : Fin t) → Fin (d l + 1) → σ → K}
  {φ : (l : Fin t) → σ → MvPowerSeries (Fin (d l)) k} {U : ℕ}

/-- The affine coordinates of the projected point. -/
noncomputable def center (v : Fin t → σ → k) (L : (l : Fin t) → Fin (d l + 1) → σ → K)
    (i : (l : Fin t) × Fin (d l)) : k :=
  (aeval (v i.1) (form (k := k) (L i.1 0)))⁻¹ * aeval (v i.1) (form (k := k) (L i.1 i.2.succ))

/-- The expansion of polynomials in the affine coordinates of the projections. -/
noncomputable def expandAt (c : (l : Fin t) × Fin (d l) → k) :
    MvPolynomial ((l : Fin t) × Fin (d l)) K →ₐ[K]
      MvPowerSeries ((l : Fin t) × Fin (d l)) k :=
  aeval fun i => MvPowerSeries.C (c i) + MvPowerSeries.X i

/-- A polynomial with zero expansion is zero. -/
theorem expandAt_injective (c : (l : Fin t) × Fin (d l) → k) :
    Function.Injective (expandAt (K := K) c) := by
  refine (injective_iff_map_eq_zero _).mpr fun P hP => ?_
  refine map_injective _ (algebraMap K k).injective ((eq_zero_of_aeval_shift c ?_).trans
    (map_zero _).symm)
  rw [aeval_map_algebraMap]
  exact hP

variable (hC : ∀ l, IsChart (V l) (v l) (L l) (φ l) U)
include hC

/-- The first form of each projection takes the value one at the parameters. -/
theorem aeval_blockSeries_form_zero (l : Fin t) :
    aeval (fun j => blockSeries φ (l, j)) (form (k := k) (L l 0)) = 1 := by
  have h := congrArg (MvPowerSeries.rename (blockEmb d l)) (hC l).first
  rw [map_one, ← AlgHom.comp_apply, comp_aeval] at h
  exact h

/-- The other forms are the affine coordinates of the projection. -/
theorem aeval_blockSeries_form_succ (l : Fin t) (i : Fin (d l)) :
    aeval (fun j => blockSeries φ (l, j)) (form (k := k) (L l i.succ)) =
      MvPowerSeries.C (center v L ⟨l, i⟩) + MvPowerSeries.X ⟨l, i⟩ := by
  have h := congrArg (MvPowerSeries.rename (blockEmb d l)) ((hC l).coords i)
  rw [map_add, MvPowerSeries.rename_C, MvPowerSeries.rename_X, ← AlgHom.comp_apply,
    comp_aeval] at h
  exact h

/-- The coordinates on the product have bounded degree over the coordinates of the projections. -/
theorem exists_relation_blockSeries [Infinite K] (q : Fin t × σ) :
    ∃ g : Polynomial (MvPolynomial ((l : Fin t) × Fin (d l)) K), g ≠ 0 ∧ g.natDegree ≤ U ∧
      Polynomial.eval₂ (expandAt (K := K) (center v L)).toRingHom (blockSeries φ q) g = 0 := by
  obtain ⟨l, j⟩ := q
  obtain ⟨N, hN, G, hG, hG0, hGV⟩ := (hC l).relation j
  let z : Fin (d l + 2) → Polynomial (MvPolynomial ((l : Fin t) × Fin (d l)) K) :=
    Fin.cons Polynomial.X (Fin.cons 1 fun i => Polynomial.C (X ⟨l, i⟩))
  refine ⟨aeval z G, fun h0 => hG0 ?_, ?_, ?_⟩
  · refine eq_zero_of_dehomogenize hG 1 fun ξ hξ => ?_
    let r : MvPolynomial ((l : Fin t) × Fin (d l)) K →ₐ[K] K :=
      aeval fun p => if h : p.1 = l then ξ (Fin.succ (Fin.succ (h ▸ p.2))) else 0
    let R : Polynomial (MvPolynomial ((l : Fin t) × Fin (d l)) K) →+* K :=
      Polynomial.eval₂RingHom r.toRingHom (ξ 0)
    have h1 : R (aeval z G) = aeval ξ G := by
      rw [aeval_def, aeval_def, ← coe_eval₂Hom, ← RingHom.comp_apply, ← coe_eval₂Hom]
      congr 1
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
      · simp only [RingHom.comp_apply, coe_eval₂Hom, eval₂_C]
        change Polynomial.eval₂ r.toRingHom (ξ 0) (Polynomial.C (C c)) = c
        rw [Polynomial.eval₂_C]
        exact r.commutes c
      · simp only [RingHom.comp_apply, coe_eval₂Hom, eval₂_X]
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
        · simp [R, z]
        · simpa [R, z] using hξ.symm
        · simp [R, z, r]
    rw [← h1, h0, map_zero]
  · rw [← aeval_map_algebraMap (MvPolynomial ((l : Fin t) × Fin (d l)) K)]
    refine (aeval_natDegree_le _ ((Finset.sup_mono (support_map_subset _ _)).trans
      hG.totalDegree_le) z (n := 1) fun i => ?_).trans (by omega)
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [z]
  · let G' : MvPolynomial σ k := aeval (Fin.cons (X j) fun i => form (L l i) :
      Fin (d l + 2) → MvPolynomial σ k) G
    have h1 : aeval (φ l) G' = 0 := (hC l).vanish _ <| mem_vanishingIdeal_iff.mpr fun w hw => by
      rw [← hGV w hw, ← AlgHom.restrictScalars_apply K, ← AlgHom.comp_apply]
      congr 1
      ext1 i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    have h2 := congrArg (MvPowerSeries.rename (blockEmb d l)) h1
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h2
    let f₁ := (Polynomial.eval₂RingHom (expandAt (K := K) (center v L)).toRingHom
      (blockSeries φ (l, j))).comp (aeval (R := K) z).toRingHom
    let f₂ := (aeval (R := k) fun j => blockSeries φ (l, j)).toRingHom.comp
      (aeval (R := K) (Fin.cons (X j) fun i => form (L l i) :
        Fin (d l + 2) → MvPolynomial σ k)).toRingHom
    suffices h : f₁ = f₂ from (RingHom.congr_fun h G).trans h2
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · change Polynomial.eval₂ _ _ (aeval z (C c)) = aeval _ (aeval _ (C c))
      rw [aeval_C, aeval_C]
      change Polynomial.eval₂ _ _ (Polynomial.C (C c)) = aeval _ (C (algebraMap K k c))
      rw [Polynomial.eval₂_C, aeval_C]
      change expandAt (center v L) (algebraMap K _ c) = _
      rw [AlgHom.commutes]
      exact IsScalarTower.algebraMap_apply K k _ c
    · change Polynomial.eval₂ _ _ (aeval z (X i)) = aeval _ (aeval _ (X i))
      rw [aeval_X, aeval_X]
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simp only [z, Fin.cons_zero, Polynomial.eval₂_X, aeval_X]
      · simp only [z, Fin.cons_zero, Fin.cons_succ, Polynomial.eval₂_one]
        exact (aeval_blockSeries_form_zero hC l).symm
      · simp only [z, Fin.cons_succ, Polynomial.eval₂_C]
        refine Eq.trans ?_ (aeval_blockSeries_form_succ hC l i).symm
        exact aeval_X _ _

/-- The coordinates of each factor, multiplied by the grading variable, are integral over the Rees
algebra of the coordinates of the projections. -/
theorem isIntegral_X_mul_C_blockSeries [Algebra.IsAlgebraic K k] [Infinite k]
    (hV : ∀ l, IsCone (V l)) (q : Fin t × σ) :
    RingHom.IsIntegralElem (R := rees K d) (reesHom (expandAt (center v L)))
      (X q.1 * C (blockSeries φ q)) := by
  obtain ⟨l, j⟩ := q
  let θ := reesHom (K := K) (d := d) (expandAt (center v L))
  let B := MvPolynomial (Fin t) (MvPowerSeries ((l : Fin t) × Fin (d l)) k)
  let _ : Algebra (rees K d) B := θ.toAlgebra
  have hθ (x : rees K d) : IsIntegral (rees K d) (θ x) := isIntegral_algebraMap
  let u (j : σ) : B := X l * C (blockSeries φ (l, j))
  have hu (P : MvPolynomial σ k) (n : ℕ) (hP : P.IsHomogeneous n) :
      aeval u P = X l ^ n * C (aeval (fun j => blockSeries φ (l, j)) P) := by
    have h1 := aeval_smul_of_isHomogeneous hP (X l : B) fun j => C (blockSeries φ (l, j))
    refine h1.trans (congrArg _ ?_)
    exact (aeval_algebraMap_apply (B := B) (fun j => blockSeries φ (l, j)) P)
  have hu0 (P : MvPolynomial σ k) (hP : P ∈ vanishingIdeal k (V l)) : aeval u P = 0 := by
    rw [← sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    have h2 := congrArg (MvPowerSeries.rename (blockEmb d l))
      ((hC l).vanish _ (homogeneousComponent_mem (hV l) hP n))
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h2
    have h3 : aeval (fun j => blockSeries φ (l, j)) (homogeneousComponent n P) = 0 := h2
    rw [hu _ n (homogeneousComponent_isHomogeneous n P), h3, map_zero, mul_zero]
  have h := isIntegralElem_of_finite (hC l).finite u hu0 j
  refine isIntegral_of_isIntegralElem (R := rees K d) _ (fun P => ?_) h
  change IsIntegral (rees K d) (aeval (R := k) _ P)
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    obtain ⟨p, hp, hp0⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
    refine ⟨p.map (algebraMap K (rees K d)), hp.map _, ?_⟩
    have h1 : (algebraMap (rees K d) B).comp (algebraMap K (rees K d)) =
        (algebraMap k B).comp (algebraMap K k) := by
      ext1 c
      change map _ (C (C c)) = C (algebraMap k _ (algebraMap K k c))
      rw [map_C]
      congr 1
      change expandAt (center v L) (algebraMap K _ c) = _
      rw [AlgHom.commutes]
      exact IsScalarTower.algebraMap_apply K k _ c
    rw [Polynomial.eval₂_map, h1, ← Polynomial.hom_eval₂, hp0, map_zero]
  | add P Q hP hQ =>
    rw [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    rw [map_mul, aeval_X]
    refine hP.mul ?_
    have h1 := hu (form (L l i)) 1 (isHomogeneous_lin _)
    change IsIntegral (rees K d) (aeval u (form (k := k) (L l i)))
    rw [h1, pow_one]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [aeval_blockSeries_form_zero hC, map_one, mul_one]
      rw [← reesHom_X (expandAt (K := K) (center v L)) l]
      exact hθ _
    · rw [aeval_blockSeries_form_succ hC]
      have h2 : expandAt (K := K) (center v L) (X ⟨l, i⟩) =
        MvPowerSeries.C (center v L ⟨l, i⟩) + MvPowerSeries.X ⟨l, i⟩ := aeval_X _ _
      rw [← h2, ← reesHom_X_mul_C_X]
      exact hθ _

/-- **The norm polynomial of a section**: its formal expansion divides a nonzero polynomial in the
projected coordinates with block degrees at most `U ^ (t * Fintype.card σ) * M l`. For §8
(`08-cut.tex`, lines 63–94, `eq:cut-multidegrees` and `eq:cut-polynomial-index`), the constant
coefficient of the minimal polynomial replaces the norm, and a uniform bound replaces the product
of the projection degrees. -/
theorem exists_norm [Algebra.IsAlgebraic K k] [Infinite K] (hV : ∀ l, IsCone (V l))
    (hVne : ∀ l, (V l).Nonempty) {A N : MvPolynomial (Fin t × σ) K} {β M : Fin t → ℕ}
    (hA : IsMultiform (β + M) (map (algebraMap K k) A))
    (hN : IsMultiform β (map (algebraMap K k) N))
    {w₁ w₂ : Fin t → σ → k} (hw₁ : ∀ l, w₁ l ∈ V l) (hw₂ : ∀ l, w₂ l ∈ V l)
    (hAw : aeval (fun q => w₁ q.1 q.2) A ≠ 0) (hNw : aeval (fun q => w₂ q.1 q.2) N ≠ 0) {e : ℕ}
    {c : Fin e → MvPolynomial (Fin t × σ) k}
    (hc : ∀ j : Fin e, IsMultiform (fun l => (e - (j : ℕ)) * M l) (c j))
    (hint : ∀ w : Fin t → σ → k, (∀ l, w l ∈ V l) → aeval (fun q => w q.1 q.2)
      (map (algebraMap K k) A ^ e + ∑ j : Fin e, c j * map (algebraMap K k) A ^ (j : ℕ) *
        map (algebraMap K k) N ^ (e - (j : ℕ))) = 0) :
    ∃ h : MvPowerSeries ((l : Fin t) × Fin (d l)) k,
      aeval (blockSeries φ) (map (algebraMap K k) A) =
        h * aeval (blockSeries φ) (map (algebraMap K k) N) ∧
      ∃ P : MvPolynomial ((l : Fin t) × Fin (d l)) K, P ≠ 0 ∧
        (∀ a ∈ P.support, ∀ l, ∑ j, a ⟨l, j⟩ ≤ U ^ (t * Fintype.card σ) * M l) ∧
        h ∣ aeval (fun i => MvPowerSeries.C (center v L i) + MvPowerSeries.X i)
          (map (algebraMap K k) P) := by
  let W := MvPowerSeries ((l : Fin t) × Fin (d l)) k
  have : Infinite k := Infinite.of_injective _ (algebraMap K k).injective
  have : IsDomain W := NoZeroDivisors.to_isDomain _
  have : IsIntegrallyClosed W := by
    have := Stacks.FieldTheory.PBasisDifferentials.isIntegrallyClosed_mvPowerSeries k
      (Fintype.card ((l : Fin t) × Fin (d l)))
    exact IsIntegrallyClosed.of_equiv
      (MvPowerSeries.renameEquiv k (Fintype.equivFin _).symm).toRingEquiv
  set a : W := aeval (blockSeries φ) A
  set n : W := aeval (blockSeries φ) N
  have ha : aeval (blockSeries φ) (map (algebraMap K k) A) = a := aeval_map_algebraMap _ _ _
  have hn : aeval (blockSeries φ) (map (algebraMap K k) N) = n := aeval_map_algebraMap _ _ _
  have ha0 : a ≠ 0 := fun h => hAw <| by
    rw [← aeval_map_algebraMap k]
    exact aeval_eq_zero_of_blockSeries hA (fun l => (hC l).mem_of_vanish) (ha.trans h) hw₁
  have hn0 : n ≠ 0 := fun h => hNw <| by
    rw [← aeval_map_algebraMap k]
    exact aeval_eq_zero_of_blockSeries hN (fun l => (hC l).mem_of_vanish) (hn.trans h) hw₂
  have hint' := aeval_blockSeries_eq_zero hVne (fun l => (hC l).vanish) hint
  simp only [map_add, map_pow, map_sum, map_mul, ha, hn] at hint'
  -- the section is a power series
  obtain ⟨h, hh⟩ : ∃ h : W, a = h * n := by
    let F := FractionRing W
    have hn0' : algebraMap W F n ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W F)).mpr hn0
    have h1 : IsIntegral W (algebraMap W F a / algebraMap W F n) := by
      refine isIntegral_of_pow_add_sum
        (fun j : Fin e => algebraMap W F (aeval (blockSeries φ) (c j)))
        (fun j => isIntegral_algebraMap) ?_
      have h2 := congrArg (algebraMap W F) hint'
      simp only [map_add, map_pow, map_sum, map_mul, map_zero] at h2
      refine (mul_eq_zero.mp (?_ : _ * algebraMap W F n ^ e = 0)).resolve_right
        (pow_ne_zero _ hn0')
      rw [← h2, add_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hn0'), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have h3 : algebraMap W F n ^ e =
          algebraMap W F n ^ (j : ℕ) * algebraMap W F n ^ (e - (j : ℕ)) := by
        rw [← pow_add, Nat.add_sub_cancel' j.2.le]
      rw [h3, div_pow, mul_assoc, ← mul_assoc (_ / _), div_mul_cancel₀ _ (pow_ne_zero _ hn0'),
        ← mul_assoc]
    obtain ⟨h, hh⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
    refine ⟨h, IsFractionRing.injective W F ?_⟩
    rw [map_mul, hh, div_mul_cancel₀ _ hn0']
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact ha0 (hh.trans (zero_mul _))
  refine ⟨h, by rw [ha, hn, hh], ?_⟩
  -- the equation of the section
  have heq : h ^ e + ∑ j : Fin e, aeval (blockSeries φ) (c j) * h ^ (j : ℕ) = 0 := by
    refine (mul_eq_zero.mp (?_ : _ * n ^ e = 0)).resolve_right (pow_ne_zero _ hn0)
    rw [← hint', hh, add_mul, mul_pow, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : n ^ e = n ^ (j : ℕ) * n ^ (e - (j : ℕ)) := by
      rw [← pow_add, Nat.add_sub_cancel' j.2.le]
    rw [h3]
    ring
  let η := expandAt (K := K) (center v L)
  let B := MvPolynomial (Fin t) W
  let _ : Algebra (rees K d) B := (reesHom η).toAlgebra
  have hu (q : Fin t × σ) : IsIntegral (rees K d) (X q.1 * C (blockSeries φ q) : B) :=
    isIntegral_X_mul_C_blockSeries hC hV q
  have hk (x : k) : IsIntegral (rees K d) (algebraMap k B x) := by
    obtain ⟨p, hp, hp0⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
    refine ⟨p.map (algebraMap K (rees K d)), hp.map _, ?_⟩
    have h1 : (algebraMap (rees K d) B).comp (algebraMap K (rees K d)) =
        (algebraMap k B).comp (algebraMap K k) := by
      ext1 c
      change map _ (C (C c)) = C (algebraMap k _ (algebraMap K k c))
      rw [map_C]
      congr 1
      change expandAt (center v L) (algebraMap K _ c) = _
      rw [AlgHom.commutes]
      exact IsScalarTower.algebraMap_apply K k _ c
    rw [Polynomial.eval₂_map, h1, ← Polynomial.hom_eval₂, hp0, map_zero]
  have hP (P : MvPolynomial (Fin t × σ) k) : IsIntegral (rees K d)
      (aeval (fun q => (X q.1 * C (blockSeries φ q) : B)) P) := by
    induction P using MvPolynomial.induction_on with
    | C x =>
      rw [aeval_C]
      exact hk x
    | add P Q hP hQ =>
      rw [map_add]
      exact hP.add hQ
    | mul_X P q hP =>
      rw [map_mul, aeval_X]
      exact hP.mul (hu q)
  let m : B := ∏ l, X l ^ M l
  have hcj (j : Fin e) : aeval (fun q => (X q.1 * C (blockSeries φ q) : B)) (c j) =
      m ^ (e - (j : ℕ)) * C (aeval (blockSeries φ) (c j)) := by
    rw [(hc j).aeval_mul (fun l => (X l : B)) fun q => C (blockSeries φ q)]
    congr 1
    · simp only [m, ← Finset.prod_pow, ← pow_mul, mul_comm]
    · exact aeval_algebraMap_apply (B := B) (blockSeries φ) (c j)
  have hint2 : IsIntegral (rees K d) (m * C h) := by
    refine isIntegral_of_pow_add_sum _ (fun j => hP (c j)) ?_
    simp only [hcj]
    have h1 : (m * C h) ^ e + ∑ j : Fin e, m ^ (e - (j : ℕ)) * C (aeval (blockSeries φ) (c j)) *
        (m * C h) ^ (j : ℕ) = m ^ e *
          C (h ^ e + ∑ j : Fin e, aeval (blockSeries φ) (c j) * h ^ (j : ℕ)) := by
      rw [map_add, map_sum, mul_add, Finset.mul_sum, mul_pow, map_pow]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have h3 : m ^ e = m ^ (j : ℕ) * m ^ (e - (j : ℕ)) := by
        rw [← pow_add, Nat.add_sub_cancel' j.2.le]
      rw [h3, map_mul, map_pow]
      ring
    rw [h1, heq, map_zero, mul_zero]
  obtain ⟨H, hH, hHh, hHw⟩ := exists_monic_of_isIntegral η M h hint2
  let _ : Algebra (MvPolynomial ((l : Fin t) × Fin (d l)) K) W := η.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial ((l : Fin t) × Fin (d l)) K) W :=
    IsScalarTower.of_algebraMap_eq fun x => (η.commutes x).symm
  have : FaithfulSMul (MvPolynomial ((l : Fin t) × Fin (d l)) K) W :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (expandAt_injective _)
  have hdeg := natDegree_minpoly_le (K := K) (blockSeries φ)
    (fun q => exists_relation_blockSeries hC q) ⟨H, hH, hHh⟩ A N hn0 hh
  rw [Fintype.card_prod, Fintype.card_fin] at hdeg
  obtain ⟨P, hP0, hPw, hPh⟩ := exists_dvd_of_monic hh0 hH hHh (blockWeight d) M hHw hdeg
  refine ⟨P, hP0, fun a ha l => ?_, hPh.trans (aeval_map_algebraMap _ _ _).symm.dvd⟩
  rw [← weight_blockWeight]
  exact hPw a ha l

end Chart

end SectionConjecture.Phase2.FiniteProjection
