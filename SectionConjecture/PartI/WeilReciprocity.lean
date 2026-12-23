import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Curves.TauCetiPlaces
import Mathlib.RingTheory.Norm.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.Eval
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Weil reciprocity

For nonzero functions `f`, `g` with disjoint divisors on a function field over an algebraically
closed field, `g(div f) = f(div g)`. The proof is the norm argument. At a place `P` of `K`,
a `K`-basis of `F` adapted to the places over `P` computes both the residue and the order of a norm.
This reduces the statement to the pair `(X, h)` on the rational function field.
-/

noncomputable section

namespace SectionConjecture.WeilReciprocity

open TauCeti.Place (ramificationIdx ramificationIdx_pos ord_algebraMap_restrict)
open TauCeti.Divisor (principal coeff_principal mem_support_principal_iff)

/-! ### Two algebraic lemmas -/

/-- A matrix that vanishes off the diagonal whenever the rank does not drop has determinant the
product of its diagonal. -/
theorem det_eq_prod_diag_of_rank {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (r : ι → ℕ) (h : ∀ i j, i ≠ j → r i ≤ r j → M i j = 0) :
    M.det = ∏ i, M i i := by
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hσ
    obtain ⟨i, hi, hr⟩ : ∃ i, σ i ≠ i ∧ r (σ i) ≤ r i := by
      by_contra! hcon
      have hle : ∀ i, r i ≤ r (σ i) := fun i ↦ by
        by_cases hi : σ i = i
        · exact (congrArg r hi).ge
        · exact (hcon i hi).le
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra! h'
        exact hσ (Equiv.ext h')
      have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ ↦ hle i)
        ⟨i, Finset.mem_univ i, hcon i hi⟩
      rw [Equiv.sum_comp σ r] at hlt
      exact hlt.false
    have hzero : (∏ j, M (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (h _ _ hi hr)
    rw [hzero, mul_zero]
  · simp

private theorem prod_zpow_const {ι G : Type*} [CommGroup G] (a : G) (s : Finset ι) (n : ι → ℤ) :
    ∏ i ∈ s, a ^ n i = a ^ ∑ i ∈ s, n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

/-! ### Values at rational places -/

section Value

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem valuation_sub_lt_one_iff (P : TauCeti.Place k F) (a : P.integers) (c : k) :
    P.valuation ((a : F) - algebraMap k F c) < 1 ↔
      IsLocalRing.residue P.integers a = algebraMap k P.ResidueField c := by
  have hsub : ((a - algebraMap k P.integers c : P.integers) : F) = (a : F) - algebraMap k F c := by
    rw [← ValuationSubring.algebraMap_apply P.integers (a - algebraMap k P.integers c),
      map_sub, ← IsScalarTower.algebraMap_apply k P.integers F, ValuationSubring.algebraMap_apply]
  rw [← hsub, ← P.residue_eq_zero_iff_valuation_lt_one, map_sub, sub_eq_zero]
  rw [IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq]

/-- A function congruent to a nonzero constant at a rational place takes that value there. -/
theorem normResidueOrOne_eq_of_valuation_sub_lt_one {P : TauCeti.Place k F} (hP : P.degree = 1)
    {f : Fˣ} {c : kˣ} (h : P.valuation ((f : F) - algebraMap k F (c : k)) < 1) :
    P.ord (f : F) = 0 ∧ P.normResidueOrOne f = c := by
  have hf : (f : F) ∈ P.integers := by
    have h1 : (f : F) - algebraMap k F (c : k) ∈ P.integers := P.mem_integers_iff.2 h.le
    have h2 := add_mem h1 (P.algebraMap_mem_integers (c : k))
    rwa [sub_add_cancel] at h2
  have hres : IsLocalRing.residue P.integers ⟨(f : F), hf⟩ =
      algebraMap k P.ResidueField (c : k) := (valuation_sub_lt_one_iff P ⟨(f : F), hf⟩ c).1 h
  have h0 : P.ord (f : F) = 0 := by
    have hnn := P.mem_integers_iff_ord_nonneg.1 hf
    have hpos : ¬ 0 < P.ord (f : F) := fun hpos ↦ by
      have h2 := (P.residue_eq_zero_iff_ord_pos (f := ⟨(f : F), hf⟩) f.ne_zero).2 hpos
      rw [hres] at h2
      exact c.ne_zero ((map_eq_zero _).1 h2)
    omega
  refine ⟨h0, Units.ext ?_⟩
  rw [TauCeti.Place.normResidueOrOne_of_ord_eq_zero h0, TauCeti.Place.coe_normResidue,
    TauCeti.Place.coe_residueUnit, hres, Algebra.norm_algebraMap, ← P.degree_eq_finrank, hP,
    pow_one]

/-- At a rational place where `f` is a unit, `f` is congruent to its value. -/
theorem valuation_sub_normResidueOrOne_lt_one {P : TauCeti.Place k F} (hP : P.degree = 1)
    {f : Fˣ} (hf : P.ord (f : F) = 0) :
    P.valuation ((f : F) - algebraMap k F (P.normResidueOrOne f : k)) < 1 := by
  obtain ⟨c, hc⟩ := P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.1 hP f
    (P.mem_integers_iff_ord_nonneg.2 hf.ge)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, P.valuation_lt_one_iff_ord_pos f.ne_zero, hf] at hc
    exact hc.false
  have hval := (normResidueOrOne_eq_of_valuation_sub_lt_one hP (f := f)
    (c := Units.mk0 c hc0) hc).2
  rw [hval]
  exact hc

private theorem ord_prod_zpow (P : TauCeti.Place k F) {ι : Type*} (s : Finset ι) (t : ι → Fˣ)
    (n : ι → ℤ) :
    P.ord ((∏ i ∈ s, t i ^ n i : Fˣ) : F) = ∑ i ∈ s, n i * P.ord (t i : F) := by
  rw [Units.coe_prod, P.ord_prod s fun i _ ↦ Units.ne_zero _]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Units.val_zpow_eq_zpow_val, P.ord_zpow]

private theorem exists_min_ord (P : TauCeti.Place k F) {ι : Type*} [Finite ι] (c : ι → F)
    (h : ∃ i, c i ≠ 0) : ∃ i₀, c i₀ ≠ 0 ∧ ∀ i, c i ≠ 0 → P.ord (c i₀) ≤ P.ord (c i) := by
  obtain ⟨i₀, hi₀, hmin⟩ :=
    Set.exists_min_image {i | c i ≠ 0} (fun i ↦ P.ord (c i)) (Set.toFinite _) h
  exact ⟨i₀, hi₀, hmin⟩

/-- The value of a function on a principal divisor, over any finite set containing the support. -/
theorem eval_principal_eq_prod (hF : TauCeti.IsFunctionField k F) (z g : Fˣ)
    {T : Finset (TauCeti.Place k F)} (hT : (principal hF z).support ⊆ T) :
    TauCeti.Divisor.eval (principal hF z) g =
      ∏ P ∈ T, P.normResidueOrOne g ^ P.ord (z : F) := by
  have h1 : ∀ P, (principal hF z) P = P.ord (z : F) := fun P ↦ coeff_principal hF z P
  rw [TauCeti.Divisor.eval_eq_finsuppProd, Finsupp.prod]
  simp only [h1]
  refine Finset.prod_subset hT fun P _ hP ↦ ?_
  rw [mem_support_principal_iff hF, not_not] at hP
  rw [hP, zpow_zero]

private theorem eval_ofPoint (P : TauCeti.Place k F) (g : Fˣ) :
    TauCeti.Divisor.eval (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint P) g =
      P.normResidueOrOne g := by
  have h := TauCeti.Divisor.eval_single P 1 g
  rwa [TauCeti.AlgebraicGeometry.WeilDivisor.single_eq_zsmul_ofPoint, one_zsmul, zpow_one] at h

end Value

open WeilCurves.FunctionField (ramIndex conormOf conormOf_apply deg_conormOf_single)

private def wcEquiv (k L : Type) [Field k] [Field L] [Algebra k L] [PerfectField k]
    [WeilCurves.FunctionField.IsFunctionField k L] :
    TauCeti.Place k L ≃ WeilCurves.FunctionField.Place k L :=
  (Place.tauCetiEquiv (AlgEquiv.refl : L ≃ₐ[k] L)).symm.trans (Place.equivWC k L)

private theorem ord_wcEquiv {k L : Type} [Field k] [Field L] [Algebra k L] [PerfectField k]
    [WeilCurves.FunctionField.IsFunctionField k L] (Q : TauCeti.Place k L) (x : L) :
    (wcEquiv k L Q).ord x = Q.ord x := by
  obtain ⟨P, rfl⟩ := (Place.tauCetiEquiv (AlgEquiv.refl : L ≃ₐ[k] L)).surjective Q
  rw [wcEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Place.equivWC_apply, Place.ord_toWC]
  exact (Place.ord_tauCetiEquiv AlgEquiv.refl P x).symm

private theorem deg_wcEquiv {k L : Type} [Field k] [Field L] [Algebra k L] [PerfectField k]
    [WeilCurves.FunctionField.IsFunctionField k L] (Q : TauCeti.Place k L) :
    (wcEquiv k L Q).deg = Q.degree := by
  obtain ⟨P, rfl⟩ := (Place.tauCetiEquiv (AlgEquiv.refl : L ≃ₐ[k] L)).surjective Q
  rw [wcEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Place.equivWC_apply,
    ← Place.degree_eq_deg_toWC, Place.degree_tauCetiEquiv]

private theorem mem_wcEquiv {k L : Type} [Field k] [Field L] [Algebra k L] [PerfectField k]
    [WeilCurves.FunctionField.IsFunctionField k L] (Q : TauCeti.Place k L) (x : L) :
    x ∈ (wcEquiv k L Q).1 ↔ x ∈ Q.integers := by
  rw [(wcEquiv k L Q).mem_iff_ord_nonneg, ord_wcEquiv, Q.mem_integers_iff_ord_nonneg]
  exact or_iff_right_of_imp fun h ↦ by rw [h, Q.ord_zero]

/-- Over algebraically closed constants, the sum of the ramification indices in a fibre
is the field extension degree. This is the degree formula for conorms of single places,
transported to Tau Ceti's normalized valuations. -/
theorem sum_ramificationIdx_eq_finrank {k K F : Type}
    [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F] [Algebra K F]
    [IsScalarTower k K F] [FiniteDimensional K F] [IsAlgClosed k]
    (hK : TauCeti.IsFunctionField k K) (hF : TauCeti.IsFunctionField k F)
    (P : TauCeti.Place k K) {s : Finset (TauCeti.Place k F)}
    (hs : ∀ Q : TauCeti.Place k F, Q ∈ s ↔ Q.restrict k K = P) :
    ∑ Q ∈ s, ramificationIdx K Q = Module.finrank K F := by
  classical
  have : WeilCurves.FunctionField.IsFunctionField k K := ⟨hK⟩
  have : WeilCurves.FunctionField.IsFunctionField k F := ⟨hF⟩
  have hr (Q : TauCeti.Place k F) :
      (wcEquiv k F Q).restrict (K := K) = wcEquiv k K (Q.restrict k K) := by
    apply WeilCurves.FunctionField.Place.ext
    ext x
    rw [WeilCurves.FunctionField.Place.mem_restrict, mem_wcEquiv, mem_wcEquiv]
    exact (Q.mem_integers_restrict_iff k K x).symm
  have he (Q : TauCeti.Place k F) :
      ramIndex K (wcEquiv k F Q) = (ramificationIdx K Q : ℤ) := by
    obtain ⟨t, ht⟩ := (Q.restrict k K).ord_surjective 1
    have hc := WeilCurves.FunctionField.ord_algebraMap_eq_ramIndex_mul (wcEquiv k F Q) t
    rw [hr, ord_wcEquiv, ord_wcEquiv, ht, mul_one] at hc
    exact hc.symm.trans (by rw [ord_algebraMap_restrict k K Q t, ht, mul_one])
  let D := conormOf F (Finsupp.single (wcEquiv k K P) 1)
  have hD (Q : TauCeti.Place k F) :
      D (wcEquiv k F Q) = if Q ∈ s then (ramificationIdx K Q : ℤ) else 0 := by
    change conormOf F (Finsupp.single (wcEquiv k K P) 1) (wcEquiv k F Q) = _
    have hiff : wcEquiv k K P = wcEquiv k K (Q.restrict k K) ↔ Q ∈ s :=
      (Equiv.apply_eq_iff_eq (wcEquiv k K)).trans (eq_comm.trans (hs Q).symm)
    simp only [conormOf_apply, hr, he, Finsupp.single_apply, hiff, mul_ite, mul_one, mul_zero]
  have hsub : D.support ⊆ s.map (wcEquiv k F).toEmbedding := by
    intro R hR
    obtain ⟨Q, rfl⟩ := (wcEquiv k F).surjective R
    refine Finset.mem_map.mpr ⟨Q, ?_, rfl⟩
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hR) (by rw [hD, ite_eq_right hn])
  have hsum : D.deg = ∑ Q ∈ s, (ramificationIdx K Q : ℤ) := by
    rw [WeilCurves.FunctionField.Divisor.deg_eq_sum_of_support_subset D hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    change D (wcEquiv k F Q) * ((wcEquiv k F Q).deg : ℤ) = _
    rw [hD, ite_eq_left hQ, deg_wcEquiv, Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
      Nat.cast_one, mul_one]
  have hdeg := deg_conormOf_single (L := F) (wcEquiv k K P)
  change D.deg = _ at hdeg
  rw [hsum, deg_wcEquiv, P.degree_eq_one_of_isAlgClosed_of_isFunctionField hK,
    Nat.cast_one, mul_one] at hdeg
  exact_mod_cast hdeg

/-! ### Bases adapted to the places over `P` -/

section Norm

variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra k F] [Algebra K F]

variable (K) in
/-- Pairs of a place `Q` of `s` and an integer below its ramification index over `K`. -/
abbrev FibreIndex (s : Finset (TauCeti.Place k F)) : Type _ :=
  Σ Q : s, Fin (ramificationIdx K (Q : TauCeti.Place k F))

variable (K) in
/-- The member at `(Q, j)` has order `j` at `Q` and order `e(R)` at the other places `R` of `s`. -/
structure IsAdapted (s : Finset (TauCeti.Place k F)) (z : FibreIndex K s → F) : Prop where
  ne_zero : ∀ i, z i ≠ 0
  ord_self : ∀ i, (i.1 : TauCeti.Place k F).ord (z i) = ((i.2 : ℕ) : ℤ)
  ord_other : ∀ i, ∀ R ∈ s, R ≠ (i.1 : TauCeti.Place k F) → R.ord (z i) = (ramificationIdx K R : ℤ)

variable (K) in
theorem exists_isAdapted (s : Finset (TauCeti.Place k F)) :
    ∃ z : FibreIndex K s → F, IsAdapted K s z := by
  classical
  choose z hz0 hz using fun i : FibreIndex K s ↦ TauCeti.Place.exists_ne_zero_forall_mem_ord_eq s
    fun R ↦ if R = (i.1 : TauCeti.Place k F) then ((i.2 : ℕ) : ℤ) else (ramificationIdx K R : ℤ)
  exact ⟨z, hz0, fun i ↦ (hz i _ i.1.2).trans (ite_eq_left rfl),
    fun i R hR h ↦ (hz i R hR).trans (ite_eq_right h)⟩

theorem IsAdapted.ord_nonneg {s : Finset (TauCeti.Place k F)} {z : FibreIndex K s → F}
    (hz : IsAdapted K s z) (i : FibreIndex K s) (Q : TauCeti.Place k F) (hQ : Q ∈ s) :
    0 ≤ Q.ord (z i) := by
  by_cases h : Q = (i.1 : TauCeti.Place k F)
  · rw [h, hz.ord_self i]
    exact Int.natCast_nonneg _
  · rw [hz.ord_other i Q hQ h]
    exact Int.natCast_nonneg _

variable [Algebra k K] [IsScalarTower k K F] [FiniteDimensional K F]

/-- **Key estimate.** If `b i₁` has least order at `P` among the nonzero coefficients, the
combination `∑ b i • z i` is nonzero, of order at most `e · ord_P (b i₁) + j₁` at the place of
`i₁`. -/
theorem IsAdapted.ord_sum_smul_le {P : TauCeti.Place k K} {s : Finset (TauCeti.Place k F)}
    {z : FibreIndex K s → F} (hz : IsAdapted K s z) (hs : ∀ Q ∈ s, Q.restrict k K = P)
    (b : FibreIndex K s → K) {i₁ : FibreIndex K s} (h₁ : b i₁ ≠ 0)
    (hmin : ∀ i, b i ≠ 0 → P.ord (b i₁) ≤ P.ord (b i)) :
    ∑ i, b i • z i ≠ 0 ∧ (i₁.1 : TauCeti.Place k F).ord (∑ i, b i • z i) ≤
      (ramificationIdx K (i₁.1 : TauCeti.Place k F) : ℤ) * P.ord (b i₁) + ((i₁.2 : ℕ) : ℤ) := by
  classical
  obtain ⟨⟨R, hRs⟩, j₁⟩ := i₁
  have hord (a : K) : R.ord (algebraMap K F a) = (ramificationIdx K R : ℤ) * P.ord a := by
    rw [ord_algebraMap_restrict k K R a, hs R hRs]
  have hself (j : Fin (ramificationIdx K R)) : R.ord (z ⟨⟨R, hRs⟩, j⟩) = ((j : ℕ) : ℤ) :=
    hz.ord_self ⟨⟨R, hRs⟩, j⟩
  have hmul {x y : ℤ} (hxy : x < y) :
      (ramificationIdx K R : ℤ) * x + ramificationIdx K R ≤ ramificationIdx K R * y := by
    have := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 hxy)
      (Int.natCast_nonneg (ramificationIdx K R))
    rwa [mul_add, mul_one] at this
  have hmul' {x y : ℤ} (hxy : x ≤ y) :
      (ramificationIdx K R : ℤ) * x ≤ ramificationIdx K R * y :=
    mul_le_mul_of_nonneg_left hxy (Int.natCast_nonneg _)
  -- In the block of `i₁`, take the least index whose coefficient has the same least order.
  obtain ⟨j₀, hj₀, hjmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun j : Fin (ramificationIdx K R) ↦
      b ⟨⟨R, hRs⟩, j⟩ ≠ 0 ∧ P.ord (b ⟨⟨R, hRs⟩, j⟩) = P.ord (b ⟨⟨R, hRs⟩, j₁⟩))
    (fun j ↦ (j : ℕ)) ⟨j₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, rfl⟩⟩
  obtain ⟨-, hb₀, hbord⟩ := Finset.mem_filter.1 hj₀
  have hj₀₁ : (j₀ : ℕ) ≤ j₁ := hjmin j₁ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, rfl⟩)
  have hj₀e : (j₀ : ℕ) < ramificationIdx K R := j₀.isLt
  obtain ⟨Z, hZ⟩ : ∃ Z : FibreIndex K s → F, ∀ i, Z i = b i • z i := ⟨_, fun _ ↦ rfl⟩
  have hsum : ∑ i, b i • z i = ∑ i, Z i := Finset.sum_congr rfl fun i _ ↦ (hZ i).symm
  have hZne (i : FibreIndex K s) (hi : b i ≠ 0) : Z i ≠ 0 := by
    rw [hZ]
    exact smul_ne_zero hi (hz.ne_zero i)
  have hZord (i : FibreIndex K s) (hi : b i ≠ 0) :
      R.ord (Z i) = (ramificationIdx K R : ℤ) * P.ord (b i) + R.ord (z i) := by
    rw [hZ, Algebra.smul_def, R.ord_mul ((map_ne_zero _).2 hi) (hz.ne_zero i), hord]
  have hZ₀ : R.ord (Z ⟨⟨R, hRs⟩, j₀⟩) =
      (ramificationIdx K R : ℤ) * P.ord (b ⟨⟨R, hRs⟩, j₁⟩) + ((j₀ : ℕ) : ℤ) := by
    rw [hZord _ hb₀, hbord, hself]
  have hlt : ∀ i ∈ (Finset.univ : Finset (FibreIndex K s)) \ {⟨⟨R, hRs⟩, j₀⟩},
      R.valuation (Z i) < R.valuation (Z ⟨⟨R, hRs⟩, j₀⟩) := by
    intro i hi
    have hne : i ≠ ⟨⟨R, hRs⟩, j₀⟩ := fun h ↦
      (Finset.mem_sdiff.1 hi).2 (Finset.mem_singleton.2 h)
    rcases eq_or_ne (b i) 0 with hbi | hbi
    · rw [hZ i, hbi, zero_smul, map_zero]
      exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hZne _ hb₀))
    rw [R.valuation_eq_exp_neg_ord (hZne _ hbi), R.valuation_eq_exp_neg_ord (hZne _ hb₀),
      WithZero.exp_lt_exp, neg_lt_neg_iff, hZ₀, hZord i hbi]
    have hm := hmin i hbi
    by_cases hQR : R = (i.1 : TauCeti.Place k F)
    · obtain ⟨⟨Q, hQs⟩, j⟩ := i
      obtain rfl : R = Q := hQR
      rw [hself j]
      rcases hm.eq_or_lt with hm | hm
      · have hj : (j₀ : ℕ) ≠ j := fun h ↦ hne (by rw [Fin.ext h])
        have hj' : (j₀ : ℕ) ≤ j :=
          hjmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbi, hm.symm⟩)
        rw [← hm]
        omega
      · have h3 := hmul hm
        omega
    · rw [hz.ord_other i R hRs hQR]
      have h3 := hmul' hm
      omega
  have hval := R.valuation.map_sum_eq_of_lt (f := Z)
    (Finset.mem_univ (⟨⟨R, hRs⟩, j₀⟩ : FibreIndex K s)) hlt
  have hne : ∑ i, Z i ≠ 0 := by
    intro h
    rw [h, map_zero] at hval
    exact (Valuation.ne_zero_iff _).2 (hZne _ hb₀) hval.symm
  have hle : R.ord (∑ i, Z i) ≤
      (ramificationIdx K R : ℤ) * P.ord (b ⟨⟨R, hRs⟩, j₁⟩) + ((j₁ : ℕ) : ℤ) := by
    have h4 : R.ord (∑ i, Z i) = R.ord (Z ⟨⟨R, hRs⟩, j₀⟩) := by
      simp only [TauCeti.Place.ord_def, hval]
    rw [h4, hZ₀]
    omega
  rw [hsum]
  exact ⟨hne, hle⟩


/-- The order-adapted family is a basis when its ramification indices sum to the extension
degree. -/
theorem exists_basis_isAdapted_of_rank (P : TauCeti.Place k K)
    {s : Finset (TauCeti.Place k F)} (hs : ∀ Q ∈ s, Q.restrict k K = P)
    (hrank : ∑ Q ∈ s, ramificationIdx K Q = Module.finrank K F) :
    ∃ B : Module.Basis (FibreIndex K s) K F, IsAdapted K s B := by
  classical
  obtain ⟨z, hz⟩ := exists_isAdapted K s
  have hcard : Fintype.card (FibreIndex K s) = Module.finrank K F := by
    calc Fintype.card (FibreIndex K s)
        = ∑ Q : s, Fintype.card (Fin (ramificationIdx K (Q : TauCeti.Place k F))) :=
          Fintype.card_sigma
      _ = ∑ Q : s, ramificationIdx K (Q : TauCeti.Place k F) := by simp only [Fintype.card_fin]
      _ = ∑ Q ∈ s, ramificationIdx K Q := Finset.sum_coe_sort s fun Q ↦ ramificationIdx K Q
      _ = _ := hrank
  have hli : LinearIndependent K z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra! hex
    obtain ⟨i₁, hi₁, hmin⟩ := exists_min_ord P g hex
    exact (hz.ord_sum_smul_le hs g hi₁ hmin).1 hg
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' z hli hcard, ?_⟩
  rwa [coe_basisOfLinearIndependentOfCardEqFinrank']

section Coefficients

variable {P : TauCeti.Place k K} {s : Finset (TauCeti.Place k F)}
  {B : Module.Basis (FibreIndex K s) K F}

/-- A function regular on the fibre has coordinates regular at `P`. -/
theorem IsAdapted.ord_repr_nonneg (hB : IsAdapted K s B) (hs : ∀ Q ∈ s, Q.restrict k K = P)
    {w : F} (hw : ∀ Q ∈ s, 0 ≤ Q.ord w) (i : FibreIndex K s) : 0 ≤ P.ord (B.repr w i) := by
  by_contra! hneg
  have hi : B.repr w i ≠ 0 := by
    intro h
    rw [h, P.ord_zero] at hneg
    exact hneg.false
  obtain ⟨i₁, hi₁, hmin⟩ := exists_min_ord P (⇑(B.repr w)) ⟨i, hi⟩
  have hle := (hB.ord_sum_smul_le hs (⇑(B.repr w)) hi₁ hmin).2
  rw [B.sum_repr w] at hle
  have h0 := hw i₁.1 i₁.1.2
  have h1 : P.ord (B.repr w i₁) ≤ -1 := by
    have := hmin i hi
    omega
  have he : (i₁.2 : ℕ) < ramificationIdx K (i₁.1 : TauCeti.Place k F) := i₁.2.isLt
  have h2 := mul_le_mul_of_nonneg_left h1
    (Int.natCast_nonneg (ramificationIdx K (i₁.1 : TauCeti.Place k F)))
  omega

/-- The coordinate at `(Q, j)` vanishes at `P` when the function vanishes to order more than `j`
at `Q`. -/
theorem IsAdapted.valuation_repr_lt_one (hB : IsAdapted K s B)
    (hs : ∀ Q ∈ s, Q.restrict k K = P) {w : F} (hw : ∀ Q ∈ s, 0 ≤ Q.ord w) (i : FibreIndex K s)
    (hi : w ≠ 0 → ((i.2 : ℕ) : ℤ) < (i.1 : TauCeti.Place k F).ord w) :
    P.valuation (B.repr w i) < 1 := by
  rcases eq_or_ne (B.repr w i) 0 with h0 | h0
  · rw [h0, map_zero]
    exact zero_lt_one
  rw [P.valuation_lt_one_iff_ord_pos h0]
  by_contra! hle
  have hzero : P.ord (B.repr w i) = 0 := le_antisymm hle (hB.ord_repr_nonneg hs hw i)
  obtain ⟨hne, hbd⟩ := hB.ord_sum_smul_le hs (⇑(B.repr w)) h0
    fun j _ ↦ hzero.le.trans (hB.ord_repr_nonneg hs hw j)
  rw [B.sum_repr w] at hne hbd
  rw [hzero, mul_zero, zero_add] at hbd
  exact absurd (hi hne) (not_lt.2 hbd)

/-- Multiplication by a function regular on the fibre has a matrix over `𝒪_P`, whose determinant
is the norm. -/
theorem IsAdapted.exists_integral_matrix [DecidableEq (FibreIndex K s)] (hB : IsAdapted K s B)
    (hs : ∀ Q ∈ s, Q.restrict k K = P) {g : F} (hg0 : g ≠ 0) (hg : ∀ Q ∈ s, 0 ≤ Q.ord g) :
    ∃ M : Matrix (FibreIndex K s) (FibreIndex K s) P.integers,
      (∀ i j, ((M i j : P.integers) : K) = B.repr (g * B j) i) ∧
        ((M.det : P.integers) : K) = Algebra.norm K g := by
  have hint : ∀ i j, B.repr (g * B j) i ∈ P.integers := fun i j ↦
    P.mem_integers_iff_ord_nonneg.2 (hB.ord_repr_nonneg hs (fun Q hQ ↦ by
      rw [Q.ord_mul hg0 (hB.ne_zero j)]
      exact add_nonneg (hg Q hQ) (hB.ord_nonneg j Q hQ)) i)
  refine ⟨Matrix.of fun i j ↦ ⟨_, hint i j⟩, fun _ _ ↦ rfl, ?_⟩
  rw [← ValuationSubring.algebraMap_apply P.integers, RingHom.map_det,
    Algebra.norm_eq_matrix_det B]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦
    (ValuationSubring.algebraMap_apply P.integers _).trans
      (Algebra.leftMulMatrix_eq_repr_mul B g i j).symm)

end Coefficients

/-- A basis adapted to the valuations above a given place. -/
theorem exists_basis_isAdapted [IsAlgClosed k] (hK : TauCeti.IsFunctionField k K)
    (hF : TauCeti.IsFunctionField k F) (P : TauCeti.Place k K) {s : Finset (TauCeti.Place k F)}
    (hs : ∀ Q : TauCeti.Place k F, Q ∈ s ↔ Q.restrict k K = P) :
    ∃ B : Module.Basis (FibreIndex K s) K F, IsAdapted K s B := by
  exact exists_basis_isAdapted_of_rank P (fun Q hQ ↦ (hs Q).mp hQ)
    (sum_ramificationIdx_eq_finrank hK hF P hs)

/-! ### The residue and the order of a norm -/

variable (K) in
/-- The norm on units. -/
abbrev normU : Fˣ →* Kˣ := Units.map (Algebra.norm K : F →* K)

omit [FiniteDimensional K F] in
/-- Coercing the norm of a unit gives the field norm. -/
theorem coe_normU (g : Fˣ) : ((normU K g : Kˣ) : K) = Algebra.norm K (g : F) := rfl

variable (K F) in
/-- The inclusion on units. -/
abbrev mapU : Kˣ →* Fˣ := Units.map (algebraMap K F : K →* F)

omit [FiniteDimensional K F] in
/-- Coercing the image of a unit gives its field image. -/
theorem coe_mapU (z : Kˣ) : ((mapU K F z : Fˣ) : F) = algebraMap K F (z : K) := rfl

/-- **Residue of a norm**: `(N g)(P) = ∏_{Q ∣ P} g(Q) ^ e(Q ∣ P)` for `g` a unit on the fibre. -/
theorem normResidueOrOne_normU [IsAlgClosed k] (hK : TauCeti.IsFunctionField k K)
    (hF : TauCeti.IsFunctionField k F) (P : TauCeti.Place k K) {s : Finset (TauCeti.Place k F)}
    (hs : ∀ Q : TauCeti.Place k F, Q ∈ s ↔ Q.restrict k K = P) {g : Fˣ}
    (hg : ∀ Q ∈ s, Q.ord (g : F) = 0) :
    P.ord (normU K g : K) = 0 ∧
      P.normResidueOrOne (normU K g) = ∏ Q ∈ s, Q.normResidueOrOne g ^ ramificationIdx K Q := by
  classical
  have hs' : ∀ Q ∈ s, Q.restrict k K = P := fun Q hQ ↦ (hs Q).1 hQ
  have hdeg (Q : TauCeti.Place k F) : Q.degree = 1 :=
    Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  obtain ⟨B, hB⟩ := exists_basis_isAdapted hK hF P hs
  obtain ⟨M, hM, hdet⟩ := hB.exists_integral_matrix hs' g.ne_zero fun Q hQ ↦ (hg Q hQ).ge
  obtain ⟨c, hc⟩ : ∃ c : FibreIndex K s → kˣ,
      ∀ i, c i = (i.1 : TauCeti.Place k F).normResidueOrOne g := ⟨_, fun _ ↦ rfl⟩
  have hclose (j : FibreIndex K s) :
      (j.1 : TauCeti.Place k F).valuation ((g : F) - algebraMap k F (c j : k)) < 1 := by
    rw [hc]
    exact valuation_sub_normResidueOrOne_lt_one (hdeg _) (hg _ j.1.2)
  have hsmall (i j : FibreIndex K s) (hr : (i.2 : ℕ) ≤ j.2) :
      P.valuation (B.repr (((g : F) - algebraMap k F (c j : k)) * B j) i) < 1 := by
    have hd (Q : TauCeti.Place k F) (hQ : Q ∈ s) :
        (g : F) - algebraMap k F (c j : k) ∈ Q.integers :=
      sub_mem (Q.mem_integers_iff_ord_nonneg.2 (hg Q hQ).ge) (Q.algebraMap_mem_integers _)
    refine hB.valuation_repr_lt_one hs' (fun Q hQ ↦ Q.mem_integers_iff_ord_nonneg.1
      (mul_mem (hd Q hQ) (Q.mem_integers_iff_ord_nonneg.2 (hB.ord_nonneg j Q hQ)))) i ?_
    intro hw0
    have hd0 : (g : F) - algebraMap k F (c j : k) ≠ 0 := left_ne_zero_of_mul hw0
    rw [(i.1 : TauCeti.Place k F).ord_mul hd0 (hB.ne_zero j)]
    by_cases h : (i.1 : TauCeti.Place k F) = (j.1 : TauCeti.Place k F)
    · have e1 : (i.1 : TauCeti.Place k F).ord (B j) = ((j.2 : ℕ) : ℤ) := by
        rw [h]
        exact hB.ord_self j
      have e2 : 0 < (i.1 : TauCeti.Place k F).ord ((g : F) - algebraMap k F (c j : k)) := by
        rw [h]
        exact ((j.1 : TauCeti.Place k F).valuation_lt_one_iff_ord_pos hd0).1 (hclose j)
      omega
    · have e1 := hB.ord_other j i.1 i.1.2 h
      have e2 := (i.1 : TauCeti.Place k F).mem_integers_iff_ord_nonneg.1 (hd _ i.1.2)
      have e3 : (i.2 : ℕ) < ramificationIdx K (i.1 : TauCeti.Place k F) := i.2.isLt
      omega
  have hsplit (i j : FibreIndex K s) : B.repr ((g : F) * B j) i =
      B.repr (((g : F) - algebraMap k F (c j : k)) * B j) i +
        algebraMap k K (c j : k) * (Finsupp.single j (1 : K)) i := by
    have h : (g : F) * B j = ((g : F) - algebraMap k F (c j : k)) * B j +
        algebraMap k K (c j : k) • B j := by
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply k K F]
      ring
    rw [h, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, B.repr_self]
  have hdiag (i : FibreIndex K s) :
      IsLocalRing.residue P.integers (M i i) = algebraMap k P.ResidueField (c i : k) := by
    refine (valuation_sub_lt_one_iff P (M i i) (c i)).1 ?_
    rw [hM, hsplit i i, Finsupp.single_eq_same, mul_one, add_sub_cancel_right]
    exact hsmall i i le_rfl
  have hoff (i j : FibreIndex K s) (hij : i ≠ j) (hr : (i.2 : ℕ) ≤ j.2) :
      IsLocalRing.residue P.integers (M i j) = 0 := by
    refine P.residue_eq_zero_iff_valuation_lt_one.2 ?_
    rw [hM, hsplit i j, Finsupp.single_apply, ite_eq_right (Ne.symm hij), mul_zero, add_zero]
    exact hsmall i j hr
  have hres : IsLocalRing.residue P.integers M.det =
      algebraMap k P.ResidueField ((∏ i, c i : kˣ) : k) := by
    rw [RingHom.map_det, det_eq_prod_diag_of_rank ((IsLocalRing.residue P.integers).mapMatrix M)
      (fun i : FibreIndex K s ↦ (i.2 : ℕ)) hoff, Units.coe_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ hdiag i
  have hprod : ∏ i, c i = ∏ Q ∈ s, Q.normResidueOrOne g ^ ramificationIdx K Q := by
    calc ∏ i, c i = ∏ i : FibreIndex K s, (i.1 : TauCeti.Place k F).normResidueOrOne g :=
          Finset.prod_congr rfl fun i _ ↦ hc i
      _ = ∏ Q : s, ∏ _j : Fin (ramificationIdx K (Q : TauCeti.Place k F)),
            (Q : TauCeti.Place k F).normResidueOrOne g := Fintype.prod_sigma _
      _ = ∏ Q : s, (Q : TauCeti.Place k F).normResidueOrOne g ^
            ramificationIdx K (Q : TauCeti.Place k F) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = _ := Finset.prod_coe_sort s fun Q ↦ Q.normResidueOrOne g ^ ramificationIdx K Q
  have hval := (valuation_sub_lt_one_iff P M.det _).2 hres
  rw [hdet] at hval
  have hfin := normResidueOrOne_eq_of_valuation_sub_lt_one (f := normU K g)
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hK) hval
  exact ⟨hfin.1, hfin.2.trans hprod⟩

/-- A function regular on the fibre and vanishing at one of its places has a norm vanishing at
`P`. -/
theorem one_le_ord_normU [IsAlgClosed k] (hK : TauCeti.IsFunctionField k K)
    (hF : TauCeti.IsFunctionField k F) (P : TauCeti.Place k K) {s : Finset (TauCeti.Place k F)}
    (hs : ∀ Q : TauCeti.Place k F, Q ∈ s ↔ Q.restrict k K = P) {g : Fˣ}
    (hg : ∀ Q ∈ s, 0 ≤ Q.ord (g : F)) {Q : TauCeti.Place k F} (hQ : Q ∈ s)
    (hgQ : 1 ≤ Q.ord (g : F)) : 1 ≤ P.ord (normU K g : K) := by
  classical
  have hs' : ∀ Q ∈ s, Q.restrict k K = P := fun Q hQ ↦ (hs Q).1 hQ
  obtain ⟨B, hB⟩ := exists_basis_isAdapted hK hF P hs
  obtain ⟨M, hM, hdet⟩ := hB.exists_integral_matrix hs' g.ne_zero hg
  have he : 0 < ramificationIdx K Q := ramificationIdx_pos K Q
  -- The column of the last basis vector at `Q` vanishes at `P`.
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (ramificationIdx K Q), (j₀ : ℕ) + 1 = ramificationIdx K Q :=
    ⟨⟨ramificationIdx K Q - 1, by omega⟩, Nat.sub_add_cancel he⟩
  have hcol (i : FibreIndex K s) :
      IsLocalRing.residue P.integers (M i ⟨⟨Q, hQ⟩, j₀⟩) = 0 := by
    refine P.residue_eq_zero_iff_valuation_lt_one.2 ?_
    rw [hM]
    refine hB.valuation_repr_lt_one hs' (fun R hR ↦ ?_) i fun _ ↦ ?_
    · rw [R.ord_mul g.ne_zero (hB.ne_zero _)]
      exact add_nonneg (hg R hR) (hB.ord_nonneg _ R hR)
    · rw [(i.1 : TauCeti.Place k F).ord_mul g.ne_zero (hB.ne_zero _)]
      have e3 : (i.2 : ℕ) < ramificationIdx K (i.1 : TauCeti.Place k F) := i.2.isLt
      by_cases h : (i.1 : TauCeti.Place k F) = Q
      · have e1 : (i.1 : TauCeti.Place k F).ord (B ⟨⟨Q, hQ⟩, j₀⟩) = ((j₀ : ℕ) : ℤ) := by
          rw [h]
          exact hB.ord_self ⟨⟨Q, hQ⟩, j₀⟩
        have e2 : 1 ≤ (i.1 : TauCeti.Place k F).ord (g : F) := by
          rw [h]
          exact hgQ
        have e4 : ramificationIdx K (i.1 : TauCeti.Place k F) = ramificationIdx K Q :=
          congrArg (ramificationIdx K) h
        omega
      · have e1 := hB.ord_other ⟨⟨Q, hQ⟩, j₀⟩ i.1 i.1.2 h
        have e2 := hg i.1 i.1.2
        omega
  have hres : IsLocalRing.residue P.integers M.det = 0 := by
    rw [RingHom.map_det]
    exact Matrix.det_eq_zero_of_column_eq_zero ⟨⟨Q, hQ⟩, j₀⟩ fun i ↦ hcol i
  have hval := P.residue_eq_zero_iff_valuation_lt_one.1 hres
  rw [hdet, ← coe_normU, P.valuation_lt_one_iff_ord_pos (Units.ne_zero _)] at hval
  omega

/-- **Order of a norm**: `ord_P (N h) = ∑_{Q ∣ P} ord_Q h`. -/
theorem ord_normU [IsAlgClosed k] (hK : TauCeti.IsFunctionField k K)
    (hF : TauCeti.IsFunctionField k F) (P : TauCeti.Place k K) {s : Finset (TauCeti.Place k F)}
    (hs : ∀ Q : TauCeti.Place k F, Q ∈ s ↔ Q.restrict k K = P) (h : Fˣ) :
    P.ord (normU K h : K) = ∑ Q ∈ s, Q.ord (h : F) := by
  classical
  have ht (Q : TauCeti.Place k F) :
      ∃ t : Fˣ, ∀ R ∈ s, R.ord (t : F) = if R = Q then 1 else 0 := by
    obtain ⟨t, ht0, ht⟩ := TauCeti.Place.exists_ne_zero_forall_mem_ord_eq s
      fun R ↦ if R = Q then 1 else 0
    exact ⟨Units.mk0 t ht0, ht⟩
  choose t ht using ht
  have hone (Q : TauCeti.Place k F) (hQ : Q ∈ s) : 1 ≤ P.ord (normU K (t Q) : K) :=
    one_le_ord_normU hK hF P hs
      (fun R hR ↦ by rw [ht Q R hR]; split_ifs <;> norm_num) hQ
      ((ht Q Q hQ).trans (ite_eq_left rfl)).ge
  -- Units have norm of order zero, so the order of a norm is linear in the orders on the fibre.
  have hlin (h : Fˣ) : P.ord (normU K h : K) =
      ∑ Q ∈ s, Q.ord (h : F) * P.ord (normU K (t Q) : K) := by
    obtain ⟨T, hT⟩ : ∃ T : Fˣ, T = ∏ Q ∈ s, t Q ^ Q.ord (h : F) := ⟨_, rfl⟩
    have hTord (R : TauCeti.Place k F) (hR : R ∈ s) : R.ord (T : F) = R.ord (h : F) := by
      rw [hT, ord_prod_zpow, Finset.sum_eq_single_of_mem R hR]
      · rw [ht R R hR, ite_eq_left rfl, mul_one]
      · intro Q _ hQR
        rw [ht Q R hR, ite_eq_right (Ne.symm hQR), mul_zero]
    have hu (R : TauCeti.Place k F) (hR : R ∈ s) : R.ord ((h / T : Fˣ) : F) = 0 := by
      rw [Units.val_div_eq_div_val, R.ord_div h.ne_zero T.ne_zero, hTord R hR, sub_self]
    have h0 := (normResidueOrOne_normU hK hF P hs hu).1
    rw [map_div, Units.val_div_eq_div_val, P.ord_div (Units.ne_zero _) (Units.ne_zero _),
      sub_eq_zero] at h0
    rw [h0, hT, map_prod]
    simp only [map_zpow]
    exact ord_prod_zpow P s _ _
  -- A uniformizer at `P` pins down the coefficients.
  obtain ⟨ϖ, hϖ0, hϖ⟩ := P.exists_ne_zero_ord_eq 1
  have hL : P.ord (normU K (mapU K F (Units.mk0 ϖ hϖ0)) : K) = (Module.finrank K F : ℤ) := by
    change P.ord (Algebra.norm K (algebraMap K F ϖ)) = _
    rw [Algebra.norm_algebraMap, P.ord_pow, hϖ, mul_one]
  have hR (Q : TauCeti.Place k F) (hQ : Q ∈ s) :
      Q.ord (mapU K F (Units.mk0 ϖ hϖ0) : F) = (ramificationIdx K Q : ℤ) := by
    change Q.ord (algebraMap K F ϖ) = _
    rw [ord_algebraMap_restrict k K Q ϖ, (hs Q).1 hQ, hϖ, mul_one]
  have hn : ∑ Q ∈ s, (ramificationIdx K Q : ℤ) = (Module.finrank K F : ℤ) := by
    exact_mod_cast sum_ramificationIdx_eq_finrank hK hF P hs
  have hsum : ∑ Q ∈ s, (ramificationIdx K Q : ℤ) * P.ord (normU K (t Q) : K) =
      ∑ Q ∈ s, (ramificationIdx K Q : ℤ) := by
    rw [hn, ← hL, hlin (mapU K F (Units.mk0 ϖ hϖ0))]
    exact Finset.sum_congr rfl fun Q hQ ↦ by rw [hR Q hQ]
  have hz : ∑ Q ∈ s, (ramificationIdx K Q : ℤ) * (P.ord (normU K (t Q) : K) - 1) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, sub_self]
  have ha (Q : TauCeti.Place k F) (hQ : Q ∈ s) : P.ord (normU K (t Q) : K) = 1 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun R hR ↦
      mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.2 (hone R hR))).1 hz Q hQ
    have he : (ramificationIdx K Q : ℤ) ≠ 0 := by exact_mod_cast (ramificationIdx_pos K Q).ne'
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left he)
  rw [hlin h]
  exact Finset.sum_congr rfl fun Q hQ ↦ by rw [ha Q hQ, mul_one]

/-! ### The two projection formulas -/

/-- The places above a given place form a finite set. -/
theorem exists_fibre (P : TauCeti.Place k K) :
    ∃ s : Finset (TauCeti.Place k F), ∀ Q, Q ∈ s ↔ Q.restrict k K = P :=
  ⟨(TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F) k K P).toFinset,
    fun _ ↦ Set.Finite.mem_toFinset _⟩

/-- The value at `Q` of a function of `K` is its value at the place below. -/
theorem normResidueOrOne_mapU [IsAlgClosed k] (hK : TauCeti.IsFunctionField k K)
    (hF : TauCeti.IsFunctionField k F) (Q : TauCeti.Place k F) (z : Kˣ) :
    Q.normResidueOrOne (mapU K F z) = (Q.restrict k K).normResidueOrOne z := by
  have he : (0 : ℤ) < ramificationIdx K Q := by exact_mod_cast ramificationIdx_pos K Q
  by_cases h0 : (Q.restrict k K).ord (z : K) = 0
  · refine (normResidueOrOne_eq_of_valuation_sub_lt_one
      (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) ?_).2
    have h := valuation_sub_normResidueOrOne_lt_one
      ((Q.restrict k K).degree_eq_one_of_isAlgClosed_of_isFunctionField hK) h0
    rw [coe_mapU, IsScalarTower.algebraMap_apply k K F, ← map_sub]
    rcases eq_or_ne ((z : K) - algebraMap k K ((Q.restrict k K).normResidueOrOne z : k)) 0
      with hx | hx
    · rw [hx, map_zero, map_zero]
      exact zero_lt_one
    · rw [Q.valuation_lt_one_iff_ord_pos ((map_ne_zero _).2 hx), ord_algebraMap_restrict k K Q]
      exact mul_pos he (((Q.restrict k K).valuation_lt_one_iff_ord_pos hx).1 h)
  · have h1 : Q.ord (mapU K F z : F) ≠ 0 := by
      rw [coe_mapU, ord_algebraMap_restrict k K Q]
      exact mul_ne_zero he.ne' h0
    rw [TauCeti.Place.normResidueOrOne_of_ord_ne_zero h1,
      TauCeti.Place.normResidueOrOne_of_ord_ne_zero h0]

/-- **Projection formula**: `z(div g) = z(div N g)` for `z ∈ Kˣ`. No disjointness is needed. -/
theorem eval_principal_mapU [IsAlgClosed k] (hK : TauCeti.IsFunctionField k K)
    (hF : TauCeti.IsFunctionField k F) (z : Kˣ) (g : Fˣ) :
    TauCeti.Divisor.eval (principal hF g) (mapU K F z) =
      TauCeti.Divisor.eval (principal hK (normU K g)) z := by
  classical
  have hmaps : ∀ Q ∈ (principal hF g).support, Q.restrict k K ∈
      (principal hF g).support.image (fun Q ↦ Q.restrict k K) ∪
        (principal hK (normU K g)).support :=
    fun Q hQ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hQ)
  rw [eval_principal_eq_prod hF g _ (Finset.Subset.refl _),
    eval_principal_eq_prod hK (normU K g) z
      (Finset.subset_union_right (s₁ := (principal hF g).support.image fun Q ↦ Q.restrict k K)),
    ← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  obtain ⟨s, hs⟩ := exists_fibre (F := F) P
  refine (Finset.prod_congr rfl fun Q hQ ↦ ?_).trans
    ((prod_zpow_const (P.normResidueOrOne z) _ fun Q ↦ Q.ord (g : F)).trans ?_)
  · rw [normResidueOrOne_mapU hK hF, (Finset.mem_filter.1 hQ).2]
  · rw [ord_normU hK hF P hs g]
    refine congrArg (P.normResidueOrOne z ^ ·) (Finset.sum_subset
      (fun Q hQ ↦ (hs Q).2 (Finset.mem_filter.1 hQ).2) fun Q hQ hQ' ↦ ?_)
    by_contra h0
    exact hQ' (Finset.mem_filter.2 ⟨(mem_support_principal_iff hF).2 h0, (hs Q).1 hQ⟩)

/-- **Projection formula**: `g(div z) = (N g)(div z)` for `z ∈ Kˣ` and `g` a unit wherever `z` is
not. -/
theorem eval_principal_normU [IsAlgClosed k] (hK : TauCeti.IsFunctionField k K)
    (hF : TauCeti.IsFunctionField k F) (z : Kˣ) (g : Fˣ)
    (h : ∀ Q : TauCeti.Place k F, Q.ord (mapU K F z : F) ≠ 0 → Q.ord (g : F) = 0) :
    TauCeti.Divisor.eval (principal hF (mapU K F z)) g =
      TauCeti.Divisor.eval (principal hK z) (normU K g) := by
  classical
  have hord (Q : TauCeti.Place k F) : Q.ord (mapU K F z : F) =
      (ramificationIdx K Q : ℤ) * (Q.restrict k K).ord (z : K) :=
    ord_algebraMap_restrict k K Q (z : K)
  have hsupp (Q : TauCeti.Place k F) : Q ∈ (principal hF (mapU K F z)).support ↔
      Q.restrict k K ∈ (principal hK z).support := by
    have he : (ramificationIdx K Q : ℤ) ≠ 0 := by exact_mod_cast (ramificationIdx_pos K Q).ne'
    rw [mem_support_principal_iff hF, mem_support_principal_iff hK, hord, mul_ne_zero_iff]
    exact ⟨And.right, fun h ↦ ⟨he, h⟩⟩
  have hmaps : ∀ Q ∈ (principal hF (mapU K F z)).support,
      Q.restrict k K ∈ (principal hK z).support := fun Q hQ ↦ (hsupp Q).1 hQ
  rw [eval_principal_eq_prod hF _ g (Finset.Subset.refl _),
    eval_principal_eq_prod hK z _ (Finset.Subset.refl _),
    ← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  obtain ⟨s, hs⟩ := exists_fibre (F := F) P
  have hsP (Q : TauCeti.Place k F) (hQ : Q ∈ s) : Q ∈ (principal hF (mapU K F z)).support :=
    (hsupp Q).2 (by rw [(hs Q).1 hQ]; exact hP)
  have hg (Q : TauCeti.Place k F) (hQ : Q ∈ s) : Q.ord (g : F) = 0 :=
    h Q ((mem_support_principal_iff hF).1 (hsP Q hQ))
  rw [(normResidueOrOne_normU hK hF P hs hg).2, ← Finset.prod_zpow]
  refine Finset.prod_congr (Finset.ext fun Q ↦ ?_) fun Q hQ ↦ ?_
  · rw [Finset.mem_filter, hs]
    exact ⟨And.right, fun hQ ↦ ⟨hsP Q ((hs Q).2 hQ), hQ⟩⟩
  · rw [hord, (hs Q).1 hQ, zpow_mul, zpow_natCast]

end Norm

/-! ### The rational function field -/

section RatFunc

open Polynomial

variable {k : Type*} [Field k]

/-- A nonzero polynomial as a unit of `k(X)`. -/
abbrev polyU (p : k[X]) (hp : p ≠ 0) : (RatFunc k)ˣ :=
  Units.mk0 (algebraMap k[X] (RatFunc k) p) (RatFunc.algebraMap_ne_zero hp)

variable (k) in
/-- The variable as a unit of `k(X)`. -/
abbrev XU : (RatFunc k)ˣ := Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero

private theorem algebraMap_const (c : k) :
    algebraMap k (RatFunc k) c = algebraMap k[X] (RatFunc k) (C c) := by
  rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]

private theorem ord_infty_XU : (TauCeti.Place.infty k).ord (XU k : RatFunc k) ≠ 0 := by
  rw [Units.val_mk0, TauCeti.Place.ord_infty, RatFunc.intDegree_X]
  norm_num

private theorem valuation_adic_lt_one {q f : k[X]} (hq : Irreducible q) (h : q ∣ f) :
    (TauCeti.Place.adicOfIrreducible hq).valuation (algebraMap k[X] (RatFunc k) f) < 1 := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero, map_zero]
    exact zero_lt_one
  rw [TauCeti.Place.valuation_lt_one_iff_ord_pos _ (RatFunc.algebraMap_ne_zero hf),
    TauCeti.Place.ord_adicOfIrreducible_algebraMap hq hf]
  exact_mod_cast Nat.pos_of_ne_zero
    ((multiplicity_ne_zero (.of_not_isUnit hq.not_isUnit hf)).mpr h)

/-- The value of a polynomial at the place of a linear polynomial. -/
private theorem normResidueOrOne_adic {q p : k[X]} (hq : Irreducible q) (hdeg : q.natDegree = 1)
    (u : (RatFunc k)ˣ) (hu : (u : RatFunc k) = algebraMap k[X] (RatFunc k) p) {c : kˣ}
    (h : q ∣ p - C (c : k)) :
    (TauCeti.Place.adicOfIrreducible hq).ord (u : RatFunc k) = 0 ∧
      (TauCeti.Place.adicOfIrreducible hq).normResidueOrOne u = c := by
  refine normResidueOrOne_eq_of_valuation_sub_lt_one
    (by rw [TauCeti.Place.degree_adicOfIrreducible, hdeg]) ?_
  rw [hu, algebraMap_const, ← map_sub]
  exact valuation_adic_lt_one hq h

/-- A quotient of polynomials of the same degree takes at infinity the quotient of their leading
coefficients. -/
private theorem valuation_infty_sub_lt_one {p q : k[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : p.natDegree = q.natDegree) :
    (TauCeti.Place.infty k).valuation (algebraMap k[X] (RatFunc k) p /
      algebraMap k[X] (RatFunc k) q -
        algebraMap k (RatFunc k) (p.leadingCoeff / q.leadingCoeff)) < 1 := by
  have hqF : algebraMap k[X] (RatFunc k) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
  set c : k := p.leadingCoeff / q.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hp) hlq
  have hxc : algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q -
      algebraMap k (RatFunc k) c =
        algebraMap k[X] (RatFunc k) (p - C c * q) / algebraMap k[X] (RatFunc k) q := by
    rw [map_sub, map_mul, algebraMap_const]
    field_simp
  rw [hxc]
  rcases eq_or_ne (p - C c * q) 0 with hS | hS
  · rw [hS, map_zero, zero_div, map_zero]
    exact zero_lt_one
  have hSdeg : (p - C c * q).natDegree < q.natDegree := by
    rw [← hdeg]
    refine natDegree_lt_natDegree hS (degree_sub_lt_left ?_ hp ?_)
    · rw [degree_C_mul hc0, degree_eq_natDegree hp, degree_eq_natDegree hq, hdeg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀]
      exact hlq
  have hSF : algebraMap k[X] (RatFunc k) (p - C c * q) ≠ 0 := RatFunc.algebraMap_ne_zero hS
  rw [TauCeti.Place.valuation_infty_lt_one_iff (div_ne_zero hSF hqF),
    RatFunc.intDegree_div hSF hqF, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega

private theorem eval_principal_linear {a : k} (ha : a ≠ 0) :
    TauCeti.Divisor.eval (principal (TauCeti.IsFunctionField.ratFunc k)
      (polyU (X - C a) (X_sub_C_ne_zero a))) (XU k) = Units.mk0 a ha := by
  rw [TauCeti.Divisor.principal_irreducible (irreducible_X_sub_C a), natDegree_X_sub_C, one_nsmul,
    TauCeti.Divisor.eval_sub, eval_ofPoint, eval_ofPoint,
    TauCeti.Place.normResidueOrOne_of_ord_ne_zero (ord_infty_XU (k := k)), div_one]
  exact (normResidueOrOne_adic (p := X) (irreducible_X_sub_C a) (natDegree_X_sub_C a) (XU k)
    RatFunc.algebraMap_X.symm (c := Units.mk0 a ha) dvd_rfl).2

/-- `X(div p) · lc p = (-1) ^ deg p · p(0)` when `p(0) ≠ 0`. -/
private theorem eval_principal_polyU [IsAlgClosed k] (n : ℕ) :
    ∀ (p : k[X]) (hp : p ≠ 0), p.natDegree = n → p.eval 0 ≠ 0 →
      ((TauCeti.Divisor.eval (principal (TauCeti.IsFunctionField.ratFunc k) (polyU p hp))
        (XU k) : kˣ) : k) * p.leadingCoeff = (-1) ^ n * p.eval 0 := by
  induction n with
  | zero =>
    intro p hp hn h0
    obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_natDegree_eq_zero hn⟩
    have halg : IsAlgebraic k ((polyU (C c) hp : (RatFunc k)ˣ) : RatFunc k) := by
      rw [Units.val_mk0, ← algebraMap_const]
      exact isAlgebraic_algebraMap c
    rw [TauCeti.Divisor.principal_eq_zero_of_isAlgebraic _ halg, TauCeti.Divisor.eval_zero]
    simp
  | succ n ih =>
    intro p hp hn h0
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp, hn]
      exact_mod_cast Nat.succ_ne_zero n)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 ha
    have hq : q ≠ 0 := right_ne_zero_of_mul hp
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact h0 (by simp)
    have hq0 : q.eval 0 ≠ 0 := fun h ↦ h0 (by rw [eval_mul, h, mul_zero])
    have hqn : q.natDegree = n := by
      rw [natDegree_mul (X_sub_C_ne_zero a) hq, natDegree_X_sub_C] at hn
      omega
    have hU : polyU ((X - C a) * q) hp = polyU (X - C a) (X_sub_C_ne_zero a) * polyU q hq :=
      Units.ext (map_mul _ _ _)
    have hih := ih q hq hqn hq0
    rw [hU, TauCeti.Divisor.principal_mul, TauCeti.Divisor.eval_add, eval_principal_linear ha0,
      Units.val_mul, Units.val_mk0, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, eval_mul,
      eval_sub, eval_X, eval_C, zero_sub, pow_succ]
    linear_combination a * hih

private theorem reciprocity_poly [IsAlgClosed k] {p q : k[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : p.natDegree = q.natDegree) (hp0 : p.eval 0 ≠ 0) (hq0 : q.eval 0 ≠ 0) :
    TauCeti.Divisor.eval (principal (TauCeti.IsFunctionField.ratFunc k) (XU k))
        (polyU p hp / polyU q hq) =
      TauCeti.Divisor.eval (principal (TauCeti.IsFunctionField.ratFunc k)
        (polyU p hp / polyU q hq)) (XU k) := by
  have hdvd (r : k[X]) : (X : k[X]) ∣ r - C (r.eval 0) :=
    X_dvd_iff.2 (by rw [coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero, sub_self])
  have hP := normResidueOrOne_adic (p := p) irreducible_X natDegree_X (polyU p hp) rfl
    (c := Units.mk0 _ hp0) (hdvd p)
  have hQ := normResidueOrOne_adic (p := q) irreducible_X natDegree_X (polyU q hq) rfl
    (c := Units.mk0 _ hq0) (hdvd q)
  have hlp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp
  have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
  have hinf : (TauCeti.Place.infty k).normResidueOrOne (polyU p hp / polyU q hq) =
      Units.mk0 _ hlp / Units.mk0 _ hlq :=
    (normResidueOrOne_eq_of_valuation_sub_lt_one (TauCeti.Place.degree_infty k) (by
      simpa only [Units.val_div_eq_div_val, Units.val_mk0] using
        valuation_infty_sub_lt_one hp hq hdeg)).2
  have eP := eval_principal_polyU q.natDegree p hp hdeg hp0
  have eQ := eval_principal_polyU q.natDegree q hq rfl hq0
  rw [TauCeti.Divisor.principal_X, TauCeti.Divisor.eval_sub, eval_ofPoint, eval_ofPoint,
    TauCeti.Place.normResidueOrOne_div hP.1 hQ.1, hP.2, hQ.2, hinf,
    TauCeti.Divisor.principal_div, TauCeti.Divisor.eval_sub]
  refine Units.ext ?_
  simp only [Units.val_div_eq_div_val, Units.val_mk0]
  rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero hq0 hlp) (Units.ne_zero _)]
  linear_combination (p.eval 0) * eQ - (q.eval 0) * eP

/-- **Weil reciprocity on `k(X)`** for the pair `(X, h)`, with `h` a unit at `0` and `∞`. -/
theorem eval_principal_X_comm [IsAlgClosed k] (h : (RatFunc k)ˣ)
    (h0 : (TauCeti.Place.adicOfIrreducible (irreducible_X (R := k))).ord (h : RatFunc k) = 0)
    (hinf : (TauCeti.Place.infty k).ord (h : RatFunc k) = 0) :
    TauCeti.Divisor.eval (principal (TauCeti.IsFunctionField.ratFunc k) (XU k)) h =
      TauCeti.Divisor.eval (principal (TauCeti.IsFunctionField.ratFunc k) h) (XU k) := by
  have hp := RatFunc.num_ne_zero h.ne_zero
  have hq := RatFunc.denom_ne_zero (h : RatFunc k)
  have hh : h = polyU (h : RatFunc k).num hp / polyU (h : RatFunc k).denom hq := Units.ext (by
    rw [Units.val_div_eq_div_val]
    exact (RatFunc.num_div_denom _).symm)
  have hdiv := (TauCeti.Place.ord_adicOfIrreducible_eq_zero_iff irreducible_X h.ne_zero).1 h0
  have hdeg : (h : RatFunc k).num.natDegree = (h : RatFunc k).denom.natDegree := by
    rw [TauCeti.Place.ord_infty] at hinf
    simp only [RatFunc.intDegree] at hinf
    omega
  have hroot {r : k[X]} (hr : ¬ (X : k[X]) ∣ r) : r.eval 0 ≠ 0 := fun e ↦
    hr (X_dvd_iff.2 (by rw [coeff_zero_eq_eval_zero, e]))
  rw [hh]
  exact reciprocity_poly hp hq hdeg (hroot hdiv.1) (hroot hdiv.2)

end RatFunc

/-! ### Weil reciprocity -/

/-- **Weil reciprocity.** `g(div f) = f(div g)` for functions with disjoint divisors on a function
field over an algebraically closed field. -/
theorem eval_principal_comm {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
    (hF : TauCeti.IsFunctionField k F) {f g : Fˣ}
    (h : Disjoint (principal hF f).support (principal hF g).support) :
    TauCeti.Divisor.eval (principal hF f) g = TauCeti.Divisor.eval (principal hF g) f := by
  by_cases hf : IsAlgebraic k (f : F)
  · -- `f` is a constant `c`, and both sides are `1`.
    have hzero := TauCeti.Divisor.principal_eq_zero_of_isAlgebraic hF hf
    obtain ⟨c, hc⟩ :=
      TauCeti.Divisor.exists_units_algebraMap_mul_of_principal_eq_of_isAlgClosed hF
        (y := f) (z := 1) (by rw [hzero, TauCeti.Divisor.principal_one])
    rw [Units.val_one, mul_one] at hc
    have hval (Q : TauCeti.Place k F) : Q.normResidueOrOne f = c :=
      (normResidueOrOne_eq_of_valuation_sub_lt_one
        (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (by
          rw [hc, sub_self, map_zero]
          exact zero_lt_one)).2
    have hsum : ∑ Q ∈ (principal hF g).support, Q.ord (g : F) = 0 :=
      (Finset.sum_congr rfl fun Q _ ↦ (coeff_principal hF g Q).symm).trans
        ((TauCeti.Divisor.degree_apply_of_isAlgClosed hF (principal hF g)).symm.trans
          (TauCeti.Divisor.degree_principal hF g))
    rw [hzero, TauCeti.Divisor.eval_zero, eval_principal_eq_prod hF g f (Finset.Subset.refl _)]
    simp only [hval]
    rw [prod_zpow_const, hsum, zpow_zero]
  · -- `f` is transcendental: `F` is finite over `k(X)` through `X ↦ f`.
    have htr : Transcendental k (f : F) := hf
    let : Algebra (RatFunc k) F := TauCeti.ratFuncAlgebraOfTranscendental htr
    have : IsScalarTower k (RatFunc k) F := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental htr
    have : FiniteDimensional (RatFunc k) F := TauCeti.isFunctionField_iff_functionField.mp hF
    have hK := TauCeti.IsFunctionField.ratFunc k
    have hfX : f = mapU (RatFunc k) F (XU k) :=
      Units.ext (TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X htr).symm
    have hunit (Q : TauCeti.Place k F) (hQ : Q.ord (mapU (RatFunc k) F (XU k) : F) ≠ 0) :
        Q.ord (g : F) = 0 := by
      rw [← hfX] at hQ
      by_contra hg
      exact Finset.disjoint_left.1 h ((mem_support_principal_iff hF).2 hQ)
        ((mem_support_principal_iff hF).2 hg)
    have hN (P : TauCeti.Place k (RatFunc k)) (hP : P.ord (XU k : RatFunc k) ≠ 0) :
        P.ord (normU (RatFunc k) g : RatFunc k) = 0 := by
      obtain ⟨s, hs⟩ := exists_fibre (F := F) P
      refine (normResidueOrOne_normU hK hF P hs fun Q hQ ↦ hunit Q ?_).1
      rw [coe_mapU, ord_algebraMap_restrict k (RatFunc k) Q, (hs Q).1 hQ]
      exact mul_ne_zero (by exact_mod_cast (ramificationIdx_pos (RatFunc k) Q).ne') hP
    rw [hfX, eval_principal_normU hK hF (XU k) g hunit, eval_principal_mapU hK hF (XU k) g]
    refine eval_principal_X_comm _ (hN _ ?_) (hN _ ord_infty_XU)
    rw [Units.val_mk0, TauCeti.Place.ord_adicOfIrreducible_X_self]
    exact one_ne_zero

end SectionConjecture.WeilReciprocity
