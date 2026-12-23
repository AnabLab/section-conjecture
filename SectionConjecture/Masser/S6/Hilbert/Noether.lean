import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Graded Noether normalization with linear forms

Let `P` be a proper homogeneous ideal of `k[X_σ]`, `k` an infinite field. There are linear
forms `ℓ₀, …, ℓ_{r-1}` that are algebraically independent modulo `P` and such that
`k[X_σ]/P` is integral over `k[ℓ₀, …, ℓ_{r-1}]`.

Proof (Hartshorne I Ex. 1.10, Eisenbud Thm 13.3). Start with `ℓ = (X_i)`. If the `ℓᵢ`
satisfy a relation modulo `P`, some homogeneous component `G` of degree `d ≥ 1` of it is
again a relation. Choose `c` with `G(c) ≠ 0` and `c_j ≠ 0`, and put
`ℓ'ᵢ = ℓᵢ - (cᵢ/c_j) ℓ_j` for `i ≠ j`. Then `G(ℓ' + (c/c_j) ℓ_j)` is a polynomial in `ℓ_j`
over `k[ℓ']` with leading coefficient `G(c)/c_jᵈ`, so `ℓ_j` is integral over `k[ℓ']`.
-/

open MvPolynomial

namespace SectionConjecture.Masser.Hilbert

noncomputable section

variable {k : Type*} [Field k]

/-- Homogeneous polynomials scale under scaling of the point. -/
lemma eval_smul_of_isHomogeneous {ι : Type*} {G : MvPolynomial ι k} {d : ℕ} (hG : G.IsHomogeneous d)
    (c : k) (x : ι → k) : eval (c • x) G = c ^ d * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : ∑ i ∈ α.support, α i = d := (hG.degree_eq_sum_deg_support hα).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- A homogeneous polynomial of positive degree vanishes at `0`. -/
lemma eval_zero_of_isHomogeneous {ι : Type*} {G : MvPolynomial ι k} {d : ℕ} (hG : G.IsHomogeneous d)
    (hd : d ≠ 0) : eval 0 G = 0 := by
  have := eval_smul_of_isHomogeneous hG 0 0
  rw [zero_smul, zero_pow hd, zero_mul] at this
  exact this

section ProdCoeff

open Polynomial

/-- The top coefficient of a product of powers of polynomials of degree `≤ 1`. -/
lemma natDegree_coeff_prod_pow {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X])
    (n : ι → ℕ) (hf : ∀ i, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i ^ n i).natDegree ≤ ∑ i ∈ s, n i ∧
      (∏ i ∈ s, f i ^ n i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff 1 ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : (f a ^ n a).natDegree ≤ n a := by
      have := natDegree_pow_le_of_le (n a) (hf a)
      rwa [mul_one] at this
    refine ⟨natDegree_mul_le_of_le h1 ih.1, ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le h1 ih.1, ih.2]
    congr 1
    have := coeff_pow_of_natDegree_le (m := n a) (hf a)
    rwa [mul_one] at this

/-- Substituting polynomials `sᵢ` of degree `≤ 1` in a form of degree `d` gives a polynomial
of degree `≤ d` whose `d`-th coefficient is the form at the linear coefficients of the `sᵢ`. -/
lemma natDegree_coeff_aeval {ι R : Type*} [CommRing R] [Algebra k R] {G : MvPolynomial ι k}
    {d : ℕ} (hG : G.IsHomogeneous d) (s : ι → R[X]) (hs : ∀ i, (s i).natDegree ≤ 1)
    (c : ι → k) (hc : ∀ i, (s i).coeff 1 = algebraMap k R (c i)) :
    (aeval s G).natDegree ≤ d ∧ (aeval s G).coeff d = algebraMap k R (eval c G) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, eval_eq]
  simp_rw [Polynomial.algebraMap_apply]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun α hα => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    have := (natDegree_coeff_prod_pow α.support s α hs).1
    rwa [hG.degree_eq_sum_deg_support hα]
  · rw [finset_sum_coeff, map_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have h2 := (natDegree_coeff_prod_pow α.support s α hs).2
    rw [← hG.degree_eq_sum_deg_support hα] at h2
    rw [Polynomial.coeff_C_mul, h2, map_mul, map_prod]
    simp only [hc, map_pow]

end ProdCoeff

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type*} (P : Ideal (MvPolynomial σ k))

/-- The `k`-algebra map `k[Y] → k[X]/P`, `Yᵢ ↦ ℓᵢ`. -/
def nnMap {m : ℕ} (ℓ : Fin m → MvPolynomial σ k) :
    MvPolynomial (Fin m) k →ₐ[k] MvPolynomial σ k ⧸ P :=
  (Ideal.Quotient.mkₐ k P).comp (aeval ℓ)

/-- Substitution of linear forms commutes with taking homogeneous components. -/
lemma homogeneousComponent_aeval {ι : Type*} {m : ℕ} (ℓ : Fin m → MvPolynomial ι k)
    (hℓ : ∀ j, (ℓ j).IsHomogeneous 1) (q : MvPolynomial (Fin m) k) (n : ℕ) :
    homogeneousComponent n (aeval ℓ q) = aeval ℓ (homogeneousComponent n q) := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent q, map_sum, map_sum]
  have hm : ∀ i, aeval ℓ (homogeneousComponent i q) ∈ homogeneousSubmodule ι k i := by
    intro i
    have := (homogeneousComponent_isHomogeneous i q).aeval ℓ hℓ
    rw [one_mul] at this
    exact this
  rw [Finset.sum_congr rfl fun i _ => homogeneousComponent_of_mem (m := n) (hm i)]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simp at h; omega), map_zero]

variable [Infinite k]

/-- One step of Noether normalization. -/
lemma nn_step {m : ℕ} (ℓ : Fin (m + 1) → MvPolynomial σ k) (hℓ : ∀ j, (ℓ j).IsHomogeneous 1)
    (hint : (nnMap P ℓ).toRingHom.IsIntegral) {G : MvPolynomial (Fin (m + 1)) k} {d : ℕ}
    (hG : G.IsHomogeneous d) (hd : d ≠ 0) (hG0 : G ≠ 0) (hGP : aeval ℓ G ∈ P) :
    ∃ ℓ' : Fin m → MvPolynomial σ k, (∀ j, (ℓ' j).IsHomogeneous 1) ∧
      (nnMap P ℓ').toRingHom.IsIntegral := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : Fin (m + 1) → k, eval c G ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hG0 (MvPolynomial.funext fun x => by rw [h x, map_zero])
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : c = 0 := funext h
    rw [this, eval_zero_of_isHomogeneous hG hd] at hc
    exact hc rfl
  set a : Fin m → k := fun i => c (j.succAbove i) / c j
  set ℓ' : Fin m → MvPolynomial σ k := fun i => ℓ (j.succAbove i) - C (a i) * ℓ j
  have hℓ' : ∀ i, (ℓ' i).IsHomogeneous 1 := fun i =>
    (hℓ _).sub (by simpa using (isHomogeneous_C _ (a i)).mul (hℓ j))
  refine ⟨ℓ', hℓ', ?_⟩
  set f := (nnMap P ℓ').toRingHom
  let : Algebra (MvPolynomial (Fin m) k) (MvPolynomial σ k ⧸ P) := f.toAlgebra
  set y := Ideal.Quotient.mk P (ℓ j)
  -- the substitution `ℓ = ℓ' + a ℓ_j` as polynomials in `ℓ_j` over `k[Y]`
  set s : Fin (m + 1) → Polynomial (MvPolynomial (Fin m) k) :=
    Fin.insertNth j Polynomial.X fun i => Polynomial.C (X i) + Polynomial.C (C (a i)) *
      Polynomial.X
  set c' : Fin (m + 1) → k := Fin.insertNth j 1 a
  have hs : ∀ i, (s i).natDegree ≤ 1 := by
    intro i
    induction i using Fin.succAboveCases j with
    | x => simp [s]
    | p i =>
      simp only [s, Fin.insertNth_apply_succAbove]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hsc : ∀ i, (s i).coeff 1 = algebraMap k _ (c' i) := by
    intro i
    induction i using Fin.succAboveCases j with
    | x => simp [s, c']
    | p i =>
      simp only [s, c', Fin.insertNth_apply_succAbove, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, Polynomial.coeff_C, mul_one]
      simp [MvPolynomial.algebraMap_eq]
  have hc'c : c' = (c j)⁻¹ • c := by
    funext i
    induction i using Fin.succAboveCases j with
    | x => simp [c', hj]
    | p i => simp [c', a, div_eq_inv_mul]
  have hevc' : eval c' G ≠ 0 := by
    rw [hc'c, eval_smul_of_isHomogeneous hG]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hj)) hc
  obtain ⟨hdeg, hcoeff⟩ := natDegree_coeff_aeval hG s hs c' hsc
  set Q := aeval s G
  -- evaluating the substitution at `y` gives back `ℓ` modulo `P`
  have heval : ∀ p : MvPolynomial (Fin (m + 1)) k,
      Polynomial.eval₂ f y (aeval s p) = nnMap P ℓ p := by
    intro p
    have : (Polynomial.eval₂RingHom f y).comp (aeval s).toRingHom = (nnMap P ℓ).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp [f, nnMap, MvPolynomial.algebraMap_eq]
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, aeval_X, Polynomial.coe_eval₂RingHom]
        induction i using Fin.succAboveCases j with
        | x => simp [s, y, nnMap]
        | p i =>
          simp only [s, Fin.insertNth_apply_succAbove, Polynomial.eval₂_add,
            Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X]
          simp only [f, nnMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp,
            Function.comp_apply, aeval_X, aeval_C, Ideal.Quotient.mkₐ_eq_mk, y, ℓ',
            MvPolynomial.algebraMap_eq, map_sub, map_mul]
          ring
    exact congrArg (fun φ => φ p) this
  -- `y` is integral over `k[ℓ']`
  have hy : IsIntegral (MvPolynomial (Fin m) k) y := by
    set u : MvPolynomial (Fin m) k := C (eval c' G)
    have hu : u ≠ 0 := by simpa [u] using hevc'
    have hQd : Q.natDegree = d := by
      refine le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [hcoeff]
      simpa [MvPolynomial.algebraMap_eq] using hevc'
    set v : MvPolynomial (Fin m) k := C (eval c' G)⁻¹
    have hvu : v * u = 1 := by
      simp only [v, u, ← map_mul, inv_mul_cancel₀ hevc', C_1]
    refine ⟨Polynomial.C v * Q, ?_, ?_⟩
    · have hlc : Q.leadingCoeff = u := by
        rw [Polynomial.leadingCoeff, hQd, hcoeff]; rfl
      rw [Polynomial.Monic, Polynomial.leadingCoeff_C_mul_of_isUnit, hlc, hvu]
      exact ⟨⟨v, u, hvu, by rw [mul_comm]; exact hvu⟩, rfl⟩
    · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change _ * Polynomial.eval₂ f y Q = 0
      rw [heval]
      simp [nnMap, Ideal.Quotient.eq_zero_iff_mem.mpr hGP]
  -- hence all of `k[ℓ]` is integral over `k[ℓ']`
  have hgen : ∀ i, IsIntegral (MvPolynomial (Fin m) k) (nnMap P ℓ (X i)) := by
    intro i
    induction i using Fin.succAboveCases j with
    | x => simpa [nnMap, y] using hy
    | p i =>
      have h1 : nnMap P ℓ (X (j.succAbove i)) = f (X i) + algebraMap k _ (a i) * y := by
        simp only [f, nnMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp,
          Function.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk, y, ℓ']
        have : Ideal.Quotient.mk P (C (a i)) = algebraMap k _ (a i) := by
          rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
        rw [map_sub, map_mul, this]
        ring
      rw [h1]
      refine (isIntegral_algebraMap (x := X i)).add ?_
      have : algebraMap k (MvPolynomial σ k ⧸ P) (a i) =
          algebraMap (MvPolynomial (Fin m) k) _ (C (a i)) := by
        simp [f, nnMap, RingHom.algebraMap_toAlgebra]
      rw [this]
      exact isIntegral_algebraMap.mul hy
  set Cl := integralClosure (MvPolynomial (Fin m) k) (MvPolynomial σ k ⧸ P)
  have hrange : ∀ p, nnMap P ℓ p ∈ Cl := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      have : nnMap P ℓ (C r) = algebraMap (MvPolynomial (Fin m) k) _ (C r) := by
        simp [f, nnMap, RingHom.algebraMap_toAlgebra]
      rw [this]
      exact Cl.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact Cl.add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact Cl.mul_mem hp (hgen i)
  intro x
  obtain ⟨p, hpm, hp⟩ := hint x
  let g : MvPolynomial (Fin (m + 1)) k →+* Cl :=
    (nnMap P ℓ).toRingHom.codRestrict Cl.toSubsemiring hrange
  have hx : IsIntegral Cl x := by
    refine ⟨p.map g, hpm.map g, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp
  exact isIntegral_trans x hx

/-- Graded Noether normalization. -/
theorem exists_noether [Finite σ] (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (hPt : P ≠ ⊤) :
    ∃ r : ℕ, ∃ ℓ : Fin r → MvPolynomial σ k, (∀ j, (ℓ j).IsHomogeneous 1) ∧
      (∀ q : MvPolynomial (Fin r) k, aeval ℓ q ∈ P → q = 0) ∧ (nnMap P ℓ).toRingHom.IsIntegral := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  suffices H : ∀ m (ℓ : Fin m → MvPolynomial σ k), (∀ j, (ℓ j).IsHomogeneous 1) →
      (nnMap P ℓ).toRingHom.IsIntegral →
      ∃ r : ℕ, ∃ ℓ : Fin r → MvPolynomial σ k, (∀ j, (ℓ j).IsHomogeneous 1) ∧
        (∀ q : MvPolynomial (Fin r) k, aeval ℓ q ∈ P → q = 0) ∧ (nnMap P ℓ).toRingHom.IsIntegral by
    refine H n (fun j => X (e.symm j)) (fun j => isHomogeneous_X _ _) ?_
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have : Ideal.Quotient.mk P p = nnMap P (fun j => X (e.symm j)) (rename e p) := by
      simp only [nnMap, AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        aeval_rename]
      congr 1
      conv_lhs => rw [← aeval_X_left_apply p]
      congr 2
      ext i
      simp
    rw [this]
    exact RingHom.isIntegralElem_map _
  intro m
  induction m with
  | zero =>
    intro ℓ hℓ hint
    refine ⟨0, ℓ, hℓ, fun q hq => ?_, hint⟩
    have hq' : q = C (q.coeff 0) := eq_C_of_isEmpty q
    rw [hq', aeval_C] at hq
    by_contra h
    rw [hq'] at h
    have h0 : q.coeff 0 ≠ 0 := fun h' => h (by rw [h', C_0])
    apply hPt
    rw [Ideal.eq_top_iff_one]
    have := P.mul_mem_left (algebraMap k _ (q.coeff 0)⁻¹) hq
    rwa [← map_mul, inv_mul_cancel₀ h0, map_one] at this
  | succ m ih =>
    intro ℓ hℓ hint
    by_cases hind : ∀ q : MvPolynomial (Fin (m + 1)) k, aeval ℓ q ∈ P → q = 0
    · exact ⟨m + 1, ℓ, hℓ, hind, hint⟩
    simp only [not_forall] at hind
    obtain ⟨q, hqP, hq0⟩ := hind
    obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d q ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hq0 (by rw [← sum_homogeneousComponent q]; simp [h])
    have hdP : aeval ℓ (homogeneousComponent d q) ∈ P := by
      rw [← homogeneousComponent_aeval ℓ hℓ]
      exact homogeneousComponent_mem_of_mem hP hqP d
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [homogeneousComponent_zero, aeval_C] at hdP
      apply hPt
      rw [Ideal.eq_top_iff_one]
      have h0 : q.coeff 0 ≠ 0 := fun h' => hd (by rw [homogeneousComponent_zero, h', C_0])
      have := P.mul_mem_left (algebraMap k _ (q.coeff 0)⁻¹) hdP
      rwa [← map_mul, inv_mul_cancel₀ h0, map_one] at this
    obtain ⟨ℓ', hℓ', hint'⟩ := nn_step P ℓ hℓ hint (homogeneousComponent_isHomogeneous d q)
      hd0 hd hdP
    exact ih ℓ' hℓ' hint'

end

end SectionConjecture.Masser.Hilbert
