import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Extension.Presentation.Submersive
import SectionConjecture.LogBound.TraceCharts.Jacobian

/-!
# Centred systems from standard smooth presentations

Trmark 453–462. `PeriodBoxes.Cut.conjugate_chart_radii` (#2715) takes centred systems on
principal opens of the cover as given. Here they come from standard smooth presentations, which
exist on a cover by principal opens (`Algebra.Smooth.exists_span_eq_top_isStandardSmooth`).

Substitute `X ↦ val + X` in the relations at the generic point (`shift`). The constant terms
vanish, and the linear terms in the unknowns form the Jacobian matrix of the presentation, which
is invertible. Every other term has weight at least two when the inputs have weight two and the
unknowns weight one.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open MvPolynomial

variable {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]

/-- The polynomial `f (p + X)` with coefficients in `S`. -/
def shift (p : ι → S) (f : MvPolynomial ι K) : MvPolynomial ι S :=
  eval₂ (C.comp (algebraMap K S)) (fun i => C (p i) + X i) f

@[simp]
theorem shift_C (p : ι → S) (a : K) : shift p (C a) = C (algebraMap K S a) := by
  simp [shift]

@[simp]
theorem shift_zero (p : ι → S) : shift p (0 : MvPolynomial ι K) = 0 := by
  simp [shift]

@[simp]
theorem shift_one (p : ι → S) : shift p (1 : MvPolynomial ι K) = 1 := by
  simp [shift]

@[simp]
theorem shift_X (p : ι → S) (i : ι) : shift p (X i : MvPolynomial ι K) = C (p i) + X i := by
  simp [shift]

@[simp]
theorem shift_add (p : ι → S) (f g : MvPolynomial ι K) :
    shift p (f + g) = shift p f + shift p g := by
  simp [shift]

@[simp]
theorem shift_mul (p : ι → S) (f g : MvPolynomial ι K) :
    shift p (f * g) = shift p f * shift p g := by
  simp [shift]

/-- Evaluating the shifted polynomial at a specialization evaluates the original polynomial at
the shifted point. -/
theorem eval_map_shift {T : Type} [CommRing T] (φ : S →+* T) (p : ι → S) (h : ι → T)
    (f : MvPolynomial ι K) :
    eval h (map φ (shift p f)) = eval₂ (φ.comp (algebraMap K S)) (fun i => φ (p i) + h i) f := by
  rw [eval_map, shift]
  change eval₂Hom φ h _ = _
  rw [eval₂_comp_left]
  congr 1
  · ext a
    simp
  · funext i
    simp

/-- The constant term of `f (p + X)` is `f (p)`. -/
theorem constantCoeff_shift (p : ι → S) (f : MvPolynomial ι K) :
    constantCoeff (shift p f) = aeval p f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

/-- Partial derivatives commute with the shift. -/
theorem pderiv_shift (p : ι → S) (i : ι) (f : MvPolynomial ι K) :
    pderiv i (shift p f) = shift p (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf =>
    rw [shift_mul, pderiv_mul, pderiv_mul, shift_add, shift_mul, shift_mul, hf, shift_X,
      map_add, pderiv_C, zero_add, pderiv_X, pderiv_X]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Ne.symm hij]

/-- The linear coefficients of `f (p + X)` are the partial derivatives of `f` at `p`. -/
theorem coeff_single_shift (p : ι → S) (i : ι) (f : MvPolynomial ι K) :
    (shift p f).coeff (Finsupp.single i 1) = aeval p (pderiv i f) := by
  have h := coeff_pderiv (i := i) (shift p f) 0
  rw [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one] at h
  rw [← h, ← constantCoeff_shift, ← pderiv_shift, constantCoeff_eq]

section Points

variable {σ : Type} (P : Algebra.Presentation K S ι σ)

namespace Point

/-- A zero `z` of the relations, under an embedding `ε` of the base, is a complex point of the
presented algebra. -/
def mk (ε : K →+* ℂ) (z : ι → ℂ) (hz : ∀ k, eval₂ ε z (P.relation k) = 0) : S →+* ℂ :=
  (aeval P.val : MvPolynomial ι K →ₐ[K] S).toRingHom.liftOfRightInverse P.σ' P.aeval_val_σ'
    ⟨eval₂Hom ε z, by
      intro f hf
      have hs : Ideal.span (Set.range P.relation) ≤ RingHom.ker (eval₂Hom ε z) :=
        Ideal.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hz k)
      apply hs
      rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
      exact hf⟩

variable {P} {ε : K →+* ℂ} {z : ι → ℂ} {hz : ∀ k, eval₂ ε z (P.relation k) = 0}

theorem mk_aeval (f : MvPolynomial ι K) : mk P ε z hz (aeval P.val f) = eval₂ ε z f :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ f

@[simp]
theorem mk_val (i : ι) : mk P ε z hz (P.val i) = z i := by
  simpa using mk_aeval (P := P) (hz := hz) (X i)

@[simp]
theorem mk_algebraMap (a : K) : mk P ε z hz (algebraMap K S a) = ε a := by
  simpa using mk_aeval (P := P) (hz := hz) (C a)

/-- A complex point is determined by its embedding of the base and its coordinates. -/
theorem eq_mk (φ : S →+* ℂ) (hε : φ.comp (algebraMap K S) = ε) (hφ : ∀ i, φ (P.val i) = z i) :
    φ = mk P ε z hz := by
  ext s
  rw [← P.aeval_val_σ' s, mk_aeval, aeval_def, eval₂_comp_left, hε]
  congr 1
  funext i
  exact hφ i

end Point

/-- The coordinates of a complex point are a zero of the relations. -/
theorem eval₂_relation (φ : S →+* ℂ) (k : σ) :
    eval₂ (φ.comp (algebraMap K S)) (fun i => φ (P.val i)) (P.relation k) = 0 := by
  change eval₂ (φ.comp (algebraMap K S)) (φ ∘ P.val) (P.relation k) = 0
  rw [← eval₂_comp_left, ← aeval_def, P.aeval_val_relation, map_zero]

end Points

omit [Algebra K S] in
/-- A polynomial in holomorphic functions is holomorphic. -/
theorem analyticOnNhd_eval₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (g : K →+* ℂ) {u : ι → E → ℂ} (hu : ∀ i, AnalyticOnNhd ℂ (u i) U)
    (f : MvPolynomial ι K) : AnalyticOnNhd ℂ (fun x => eval₂ g (fun i => u i x) f) U := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂_C]
    exact analyticOnNhd_const
  | add f h hf hh =>
    simp only [eval₂_add]
    exact hf.add hh
  | mul_X f i hf =>
    simp only [eval₂_mul, eval₂_X]
    exact hf.mul (hu i)

section Centred

open Matrix

variable {R : Type} [CommRing R] {d : R} {K : Type} [CommRing K]
  [Algebra K (Localization.Away d)] {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
  [DecidableEq σ] (P : Algebra.SubmersivePresentation K (Localization.Away d) ι σ)

namespace Centred

/-- The inputs: the generators that are not paired with a relation. -/
abbrev Inputs : Type := {i : ι // i ∉ Set.range P.map}

open Classical in
instance : Fintype (Inputs P) := Subtype.fintype _

/-- The generators are the inputs and the unknowns, one for each relation. -/
def split : Inputs P ⊕ σ ≃ ι :=
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.ofInjective P.map P.map_inj)
    (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range P.map)))

omit [Fintype ι] [DecidableEq σ] in
@[simp]
theorem split_inl (u : Inputs P) : split P (Sum.inl u) = u.1 := rfl

omit [Fintype ι] [DecidableEq σ] in
@[simp]
theorem split_inr (k : σ) : split P (Sum.inr k) = P.map k := rfl

/-- Numbering of the inputs. -/
def eX : Fin (Fintype.card (Inputs P)) ≃ Inputs P := (Fintype.equivFin _).symm

variable (σ) in
/-- Numbering of the unknowns and of the relations. -/
def eY : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin _).symm

/-- The increment of the generators with the given increments of the inputs and unknowns. -/
def incr (x : Fin (Fintype.card (Inputs P)) → ℂ) (y : Fin (Fintype.card σ) → ℂ) (i : ι) : ℂ :=
  Sum.elim (fun u => x ((eX P).symm u)) (fun k => y ((eY σ).symm k)) ((split P).symm i)

/-- The exponents of the inputs in a monomial. -/
def expX (α : ι →₀ ℕ) (j : Fin (Fintype.card (Inputs P))) : ℕ := α ((eX P) j).1

/-- The exponents of the unknowns in a monomial. -/
def expY (α : ι →₀ ℕ) (k : Fin (Fintype.card σ)) : ℕ := α (P.map ((eY σ) k))

/-- The relations at the generic point, shifted to be centred there. -/
def shifted (k : σ) : MvPolynomial ι (Localization.Away d) := shift P.val (P.relation k)

/-- The weight: inputs count twice, unknowns once. -/
def weight (α : ι →₀ ℕ) : ℕ := 2 * ∑ j, expX P α j + ∑ k, expY P α k

/-- The monomials of weight at least two in some shifted relation. -/
def monomials : Finset (ι →₀ ℕ) :=
  (Finset.univ.biUnion fun k => (shifted P k).support).filter fun α => 2 ≤ weight P α

/-- The linear part in the unknowns: the Jacobian matrix at the generic point. -/
def jac : Matrix (Fin (Fintype.card σ)) (Fin (Fintype.card σ)) (Localization.Away d) :=
  fun k l => (shifted P ((eY σ) k)).coeff (Finsupp.single (P.map ((eY σ) l)) 1)

omit [Fintype ι] [DecidableEq ι] in
theorem jac_eq : jac P = ((aeval P.val).toRingHom.mapMatrix P.jacobiMatrix)ᵀ.submatrix
    (eY σ) (eY σ) := by
  ext k l
  simp [jac, shifted, coeff_single_shift, Algebra.PreSubmersivePresentation.jacobiMatrix_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem isUnit_jac : IsUnit (jac P) := by
  rw [isUnit_iff_isUnit_det, jac_eq, det_submatrix_equiv_self, det_transpose,
    ← RingHom.map_det]
  have h := P.jacobian_isUnit
  rwa [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, P.algebraMap_eq] at h

variable {P}

omit [DecidableEq σ] in
theorem incr_input (x : Fin (Fintype.card (Inputs P)) → ℂ) (y : Fin (Fintype.card σ) → ℂ)
    (j : Fin (Fintype.card (Inputs P))) : incr P x y ((eX P) j).1 = x j := by
  have h : (split P).symm ((eX P) j).1 = Sum.inl ((eX P) j) := (split P).symm_apply_eq.mpr rfl
  simp [incr, h]

omit [DecidableEq σ] in
theorem incr_unknown (x : Fin (Fintype.card (Inputs P)) → ℂ) (y : Fin (Fintype.card σ) → ℂ)
    (l : Fin (Fintype.card σ)) : incr P x y (P.map ((eY σ) l)) = y l := by
  have h : (split P).symm (P.map ((eY σ) l)) = Sum.inr ((eY σ) l) :=
    (split P).symm_apply_eq.mpr rfl
  simp [incr, h]

omit [DecidableEq σ] in
/-- A monomial at the increment splits into the inputs and the unknowns. -/
theorem prod_incr (x : Fin (Fintype.card (Inputs P)) → ℂ) (y : Fin (Fintype.card σ) → ℂ)
    (α : ι →₀ ℕ) : ∏ i, incr P x y i ^ α i =
      (∏ j, x j ^ expX P α j) * ∏ l, y l ^ expY P α l := by
  rw [← (split P).prod_comp, Fintype.prod_sum_type, ← (eX P).prod_comp, ← (eY σ).prod_comp]
  simp only [split_inl, split_inr, expX, expY]
  congr 1
  · exact Finset.prod_congr rfl fun j _ => by rw [incr_input]
  · exact Finset.prod_congr rfl fun l _ => by rw [incr_unknown]

/-- A monomial of weight less than two is constant or a single unknown. -/
theorem low {α : ι →₀ ℕ} (h : weight P α < 2) :
    α = 0 ∨ ∃ l, α = Finsupp.single (P.map ((eY σ) l)) 1 := by
  have hX : ∀ j, expX P α j = 0 := fun j => by
    have := Finset.single_le_sum (f := expX P α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    unfold weight at h
    omega
  have hY : ∑ l, expY P α l ≤ 1 := by unfold weight at h; omega
  have hin (i : ι) (hi : i ∉ Set.range P.map) : α i = 0 := by
    have := hX ((eX P).symm ⟨i, hi⟩)
    simpa [expX] using this
  by_cases hz : ∀ l, expY P α l = 0
  · left
    ext i
    by_cases hi : i ∈ Set.range P.map
    · obtain ⟨k, rfl⟩ := hi
      simpa [expY] using hz ((eY σ).symm k)
    · exact hin i hi
  · right
    simp only [not_forall] at hz
    obtain ⟨l, hl⟩ := hz
    have hl1 : expY P α l = 1 := by
      have := Finset.single_le_sum (f := expY P α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      omega
    refine ⟨l, ?_⟩
    ext i
    by_cases hi : i ∈ Set.range P.map
    · obtain ⟨k, rfl⟩ := hi
      by_cases hk : k = (eY σ) l
      · subst hk
        simpa [expY] using hl1
      · have hne : (eY σ).symm k ≠ l := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
        have h2 := Finset.add_le_sum (f := expY P α) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ l) (Finset.mem_univ ((eY σ).symm k)) (Ne.symm hne)
        have h0 : expY P α ((eY σ).symm k) = 0 := by omega
        rw [Finsupp.single_eq_of_ne (fun h => hk (P.map_inj h))]
        simpa [expY] using h0
    · rw [hin i hi, Finsupp.single_eq_of_ne (fun h => hi ⟨_, h.symm⟩)]

/-- **The centred equation at a specialization.** Expand the relation `k` at the shifted point
into its constant term (zero), its linear part in the unknowns (the Jacobian) and the terms of
weight at least two. -/
theorem eval_relation (ψ : Localization.Away d →+* ℂ) (x : Fin (Fintype.card (Inputs P)) → ℂ)
    (y : Fin (Fintype.card σ) → ℂ) (k : σ) :
    eval₂ (ψ.comp (algebraMap K _)) (fun i => ψ (P.val i) + incr P x y i) (P.relation k) =
      ∑ l, ψ (jac P ((eY σ).symm k) l) * y l + ∑ α ∈ monomials P,
        ψ ((shifted P k).coeff α) * ((∏ j, x j ^ expX P α j) * ∏ l, y l ^ expY P α l) := by
  classical
  let G (α : ι →₀ ℕ) := ψ ((shifted P k).coeff α) * ∏ i, incr P x y i ^ α i
  let L : Finset (ι →₀ ℕ) :=
    insert 0 (Finset.univ.image fun l => Finsupp.single (P.map ((eY σ) l)) 1)
  let T := (shifted P k).support ∪ monomials P ∪ L
  have hG (α) (hα : α ∉ (shifted P k).support) : G α = 0 := by
    simp [G, Finsupp.notMem_support_iff.mp hα]
  have h1 : eval₂ (ψ.comp (algebraMap K _)) (fun i => ψ (P.val i) + incr P x y i)
      (P.relation k) = ∑ α ∈ T, G α := by
    rw [← eval_map_shift, eval_map, eval₂_eq']
    exact Finset.sum_subset (fun α h => Finset.mem_union_left _ (Finset.mem_union_left _ h))
      fun α _ hα => hG α hα
  rw [h1, ← Finset.sum_filter_add_sum_filter_not T (fun α => 2 ≤ weight P α), add_comm]
  congr 1
  · -- the low part
    have hL : ∑ α ∈ T.filter (fun α => ¬2 ≤ weight P α), G α = ∑ α ∈ L, G α := by
      symm
      refine Finset.sum_subset (fun α hα => Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ hα, ?_⟩) (fun α hα hn => ?_)
      · rcases Finset.mem_insert.mp hα with rfl | hα
        · simp [weight, expX, expY]
        · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hα
          have : weight P (Finsupp.single (P.map ((eY σ) l)) 1) = 1 := by
            have hx (j) : expX P (Finsupp.single (P.map ((eY σ) l)) 1) j = 0 := by
              simp only [expX]
              exact Finsupp.single_eq_of_ne fun h => ((eX P) j).2 ⟨_, h.symm⟩
            have hy (l') : expY P (Finsupp.single (P.map ((eY σ) l)) 1) l' =
                if l = l' then 1 else 0 := by
              simp only [expY, Finsupp.single_apply, P.map_inj.eq_iff,
                (eY σ).injective.eq_iff]
            simp [weight, hx, hy]
          omega
      · exfalso
        rcases low (P := P) (not_le.mp (Finset.mem_filter.mp hα).2) with rfl | ⟨l, rfl⟩
        · exact hn (Finset.mem_insert_self _ _)
        · exact hn (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩))
    rw [hL, Finset.sum_insert, Finset.sum_image]
    · have h0 : G 0 = 0 := by
        simp only [G, ← constantCoeff_eq, shifted, constantCoeff_shift, P.aeval_val_relation,
          map_zero, zero_mul]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [G, jac, Equiv.apply_symm_apply]
      congr 1
      rw [Fintype.prod_eq_single (P.map ((eY σ) l)), Finsupp.single_eq_same, pow_one,
        incr_unknown]
      intro i hi
      rw [Finsupp.single_eq_of_ne hi, pow_zero]
    · intro l _ l' _ h
      exact (eY σ).injective (P.map_inj (Finsupp.single_left_injective one_ne_zero h))
    · intro h
      obtain ⟨l, -, hl⟩ := Finset.mem_image.mp h
      exact Finsupp.single_ne_zero.mpr one_ne_zero hl
  · -- the high part
    refine (Finset.sum_subset (fun α hα => Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hα), (Finset.mem_filter.mp hα).2⟩)
      (fun α hα hn => ?_)).symm.trans ?_
    · refine hG α fun hs => hn (Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hα).2⟩)
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hs⟩
    · exact Finset.sum_congr rfl fun α _ => by simp only [G]; rw [prod_incr]

end Centred

open Centred in
/-- **The centred system of a standard smooth presentation.** Solve for the unknowns paired
with the relations. The coefficients are those of the shifted relations at the generic point,
and the linear part is the Jacobian matrix of the presentation. -/
def SubmersivePresentation.centred : Equations R where
  d := d
  n := Fintype.card (Inputs P)
  m := Fintype.card σ
  J := (isUnit_jac P).unit
  I := monomials P
  a α := expX P α.1
  b α := expY P α.1
  weight α := (Finset.mem_filter.mp α.2).2
  coeff α k := -(shifted P ((eY σ) k)).coeff α.1

namespace Centred

variable {P}

theorem centred_J : (SubmersivePresentation.centred P).J.val = jac P :=
  (isUnit_jac P).unit_spec

theorem mulVec_apply (ψ : Localization.Away d →+* ℂ) (y : Fin (Fintype.card σ) → ℂ)
    (k : Fin (Fintype.card σ)) :
    (ψ.mapMatrix (SubmersivePresentation.centred P).J.val *ᵥ y) k =
      ∑ l, ψ (jac P k l) * y l := by
  simp only [mulVec, dotProduct, centred_J]
  rfl

theorem rhs_apply (ψ : Localization.Away d →+* ℂ) (x : Fin (Fintype.card (Inputs P)) → ℂ)
    (y : Fin (Fintype.card σ) → ℂ) (k : Fin (Fintype.card σ)) :
    (SubmersivePresentation.centred P).rhs ψ x y k = -∑ α ∈ monomials P,
      ψ ((shifted P ((eY σ) k)).coeff α) * ((∏ j, x j ^ expX P α j) * ∏ l, y l ^ expY P α l) := by
  change (∑ i : {α // α ∈ monomials P}, ((∏ j, x j ^ expX P i.1 j) *
    ∏ l, y l ^ expY P i.1 l) • fun k' : Fin (Fintype.card σ) =>
      ψ (-(shifted P ((eY σ) k')).coeff i.1)) k = _
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, map_neg, mul_neg, Finset.sum_neg_distrib]
  rw [← Finset.sum_coe_sort (monomials P)]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun α _ => mul_comm _ _)

/-- The relation numbered `k` at the shifted point is the difference of the two sides of the
centred system. -/
theorem eval_relation_eq (ψ : Localization.Away d →+* ℂ)
    (x : Fin (Fintype.card (Inputs P)) → ℂ) (y : Fin (Fintype.card σ) → ℂ)
    (k : Fin (Fintype.card σ)) :
    eval₂ (ψ.comp (algebraMap K _)) (fun i => ψ (P.val i) + incr P x y i)
      (P.relation ((eY σ) k)) =
      (ψ.mapMatrix (SubmersivePresentation.centred P).J.val *ᵥ y) k -
        (SubmersivePresentation.centred P).rhs ψ x y k := by
  rw [eval_relation, mulVec_apply, rhs_apply, Equiv.symm_apply_apply, sub_neg_eq_add]

end Centred

open Centred in
/-- **Solutions of the centred system are the nearby points.** At a specialization `ψ` of the
principal open, increments `(x, y)` of the inputs and unknowns solve the centred system exactly
when the shifted coordinates are a zero of every relation. -/
theorem SubmersivePresentation.centred_iff (ψ : Localization.Away d →+* ℂ)
    (x : Fin (Fintype.card (Inputs P)) → ℂ) (y : Fin (Fintype.card σ) → ℂ) :
    ψ.mapMatrix (centred P).J.val *ᵥ y = (centred P).rhs ψ x y ↔
      ∀ k, eval₂ (ψ.comp (algebraMap K _)) (fun i => ψ (P.val i) + incr P x y i)
        (P.relation k) = 0 := by
  rw [funext_iff]
  constructor
  · intro h k
    obtain ⟨k', rfl⟩ := (eY σ).surjective k
    rw [eval_relation_eq, h k', sub_self]
  · intro h k'
    exact sub_eq_zero.mp ((eval_relation_eq ψ x y k').symm.trans (h _))

namespace Centred

variable {P}

omit [DecidableEq σ] in
@[simp]
theorem incr_zero : incr P 0 0 = 0 := by
  funext i
  simp only [incr, Pi.zero_apply]
  rcases (split P).symm i with u | k <;> rfl

omit [DecidableEq σ] in
/-- The increment is holomorphic in the inputs when the unknowns are. -/
theorem analyticOnNhd_incr {U : Set (Fin (Fintype.card (Inputs P)) → ℂ)}
    {f : (Fin (Fintype.card (Inputs P)) → ℂ) → Fin (Fintype.card σ) → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (i : ι) : AnalyticOnNhd ℂ (fun x => incr P x (f x) i) U := by
  intro x hx
  simp only [incr]
  rcases (split P).symm i with u | k
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (Fintype.card (Inputs P)) => ℂ)
      ((eX P).symm u)).analyticAt _
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (Fintype.card σ) => ℂ)
      ((eY σ).symm k)).analyticAt _).comp (hf x hx)

omit [DecidableEq σ] in
/-- Coordinates of a point from its input and unknown increments. -/
theorem coords_eq {χ ψ : Localization.Away d →+* ℂ} {x : Fin (Fintype.card (Inputs P)) → ℂ}
    (hx : ∀ j, χ (P.val ((eX P) j).1) = ψ (P.val ((eX P) j).1) + x j) (i : ι) :
    χ (P.val i) = ψ (P.val i) + incr P x
      (fun l => χ (P.val (P.map ((eY σ) l))) - ψ (P.val (P.map ((eY σ) l)))) i := by
  rcases h : (split P).symm i with u | k
  · have hi : i = ((eX P) ((eX P).symm u)).1 := by
      rw [Equiv.apply_symm_apply, ← split_inl P u, ← h, Equiv.apply_symm_apply]
    simp only [incr, h, Sum.elim_inl]
    rw [hi, hx]
  · have hi : i = P.map ((eY σ) ((eY σ).symm k)) := by
      rw [Equiv.apply_symm_apply, ← split_inr P k, ← h, Equiv.apply_symm_apply]
    simp only [incr, h, Sum.elim_inr]
    rw [hi]
    ring

end Centred

open Centred Real in
/-- **The points of the chart.** Where the centred system is solved at the lift `φ`
(`Presentation.Solved`, as `Cut.conjugate_chart_radii` provides), its analytic branch gives a
holomorphic family of complex points of the principal open on the whole ball of radius
`exp (-C (1 + L))`. They lie over the same embedding of the base, the lift is at the centre, and
every point over that embedding with the given inputs and unknowns near those of the lift is on
the family. -/
theorem SubmersivePresentation.points {C L : ℝ} {φ : R →+* ℂ}
    (h : (centred P).normalized.Solved C L φ) :
    ∃ ψ : Localization.Away d →+* ℂ, ψ.comp (algebraMap R _) = φ ∧
      ∃ q : (Fin (Fintype.card (Inputs P)) → ℂ) → Localization.Away d →+* ℂ, q 0 = ψ ∧
        (∀ x ∈ Metric.ball 0 (exp (-C * (1 + L))),
          (q x).comp (algebraMap K _) = ψ.comp (algebraMap K _) ∧
          ∀ j, q x (P.val ((eX P) j).1) = ψ (P.val ((eX P) j).1) + x j) ∧
        (∀ s, AnalyticOnNhd ℂ (fun x => q x s) (Metric.ball 0 (exp (-C * (1 + L))))) ∧
        ∃ η > 0, ∀ x ∈ Metric.ball 0 (exp (-C * (1 + L))), ∀ χ : Localization.Away d →+* ℂ,
          χ.comp (algebraMap K _) = ψ.comp (algebraMap K _) →
          (∀ j, χ (P.val ((eX P) j).1) = ψ (P.val ((eX P) j).1) + x j) →
          (∀ l, ‖χ (P.val (P.map ((eY σ) l))) - ψ (P.val (P.map ((eY σ) l)))‖ < η) →
          χ = q x := by
  classical
  set ρ := exp (-C * (1 + L))
  have hs : ∃ ψ : Localization.Away d →+* ℂ, ψ.comp (algebraMap R _) = φ ∧
      ∃ f : (Fin (Fintype.card (Inputs P)) → ℂ) → Fin (Fintype.card σ) → ℂ, f 0 = 0 ∧
        AnalyticOnNhd ℂ f (Metric.ball 0 ρ) ∧ ∃ η ∈ Set.Ioc (0 : ℝ) 1,
          ∀ x ∈ Metric.ball 0 ρ, ‖f x‖ < η ∧ ∀ y, ‖y‖ < η →
            (ψ.mapMatrix (centred P).J.val *ᵥ y = (centred P).rhs ψ x y ↔ f x = y) :=
    (centred P).solution h
  obtain ⟨ψ, hψ, f, h0, ha, η, hη, hf⟩ := hs
  have hz (x : Fin (Fintype.card (Inputs P)) → ℂ) (hx : x ∈ Metric.ball 0 ρ) (k : σ) :
      eval₂ (ψ.comp (algebraMap K _)) (fun i => ψ (P.val i) + incr P x (f x) i)
        (P.relation k) = 0 :=
    ((centred_iff P ψ x (f x)).mp (((hf x hx).2 (f x) (hf x hx).1).mpr rfl)) k
  let q (x : Fin (Fintype.card (Inputs P)) → ℂ) : Localization.Away d →+* ℂ :=
    if hx : x ∈ Metric.ball 0 ρ then Point.mk P.toPresentation (ψ.comp (algebraMap K _))
      (fun i => ψ (P.val i) + incr P x (f x) i) (hz x hx) else ψ
  have hq (x) (hx : x ∈ Metric.ball 0 ρ) : q x = Point.mk P.toPresentation
      (ψ.comp (algebraMap K _)) (fun i => ψ (P.val i) + incr P x (f x) i) (hz x hx) := by
    simp only [q, hx, ↓reduceDIte]
  have h0b : (0 : Fin (Fintype.card (Inputs P)) → ℂ) ∈ Metric.ball 0 ρ :=
    Metric.mem_ball_self (exp_pos _)
  refine ⟨ψ, hψ, q, ?_, fun x hx => ⟨?_, fun j => ?_⟩, fun s => ?_, η, hη.1, ?_⟩
  · rw [hq 0 h0b]
    refine (Point.eq_mk ψ rfl fun i => ?_).symm
    change ψ (P.val i) = ψ (P.val i) + incr P 0 (f 0) i
    rw [h0, incr_zero, Pi.zero_apply, add_zero]
  · ext a
    simp [hq x hx]
  · rw [hq x hx, Point.mk_val, incr_input]
  · have he : ∀ x ∈ Metric.ball 0 ρ, q x s = eval₂ (ψ.comp (algebraMap K _))
        (fun i => ψ (P.val i) + incr P x (f x) i) (P.σ' s) := fun x hx => by
      rw [hq x hx]
      conv_lhs => rw [← P.aeval_val_σ' s]
      exact Point.mk_aeval _
    refine AnalyticOnNhd.congr Metric.isOpen_ball ?_ fun x hx => (he x hx).symm
    exact analyticOnNhd_eval₂ _ (fun i => analyticOnNhd_const.add (analyticOnNhd_incr ha i)) _
  · intro x hx χ hχ hin hun
    let y : Fin (Fintype.card σ) → ℂ :=
      fun l => χ (P.val (P.map ((eY σ) l))) - ψ (P.val (P.map ((eY σ) l)))
    have hc (i : ι) : χ (P.val i) = ψ (P.val i) + incr P x y i := coords_eq hin i
    have hzero (k : σ) : eval₂ (ψ.comp (algebraMap K _)) (fun i => ψ (P.val i) + incr P x y i)
        (P.relation k) = 0 := by
      have := eval₂_relation P.toPresentation χ k
      rw [hχ] at this
      simpa only [hc] using this
    have hy : ‖y‖ < η := (pi_norm_lt_iff hη.1).mpr hun
    have hfy : f x = y := ((hf x hx).2 y hy).mp ((centred_iff P ψ x y).mpr hzero)
    rw [hq x hx]
    refine Point.eq_mk χ hχ fun i => ?_
    rw [hc i, hfy]

end Centred

end
end SectionConjecture.LogBound.TraceCharts
