import SectionConjecture.Phase2.MinimalProducts.Greedy
import SectionConjecture.Masser.S6.Hilbert.Specialize

/-!
# Components of bounded hypersurface sections

Let `p` be a homogeneous prime ideal cut out in degree `D` and `P` a form of degree `e` outside `p`.
The components of the section of `p` by `P` are cut out in a degree bounded in terms of `D`, `e` and
the number of variables (`CutBy.of_mem_minimalPrimes`), and their number is bounded as well
(`ncard_minimalPrimes_le`). In §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`05-minimal.tex`, proof of `prop:minimal-products`) this is ordinary Bézout.

Both bounds come from the monic relations of `exists_monic_relation`. For the first, a point `v`
outside a cone is separated from it by a relation of a coordinate over linear forms which vanish at
`v`. For the second, a general fibre of a finite projection contains a point of each component which
lies in no other component, and the relations bound the number of points of this fibre.
-/

open MvPolynomial

namespace SectionConjecture.Phase2.MinimalProducts

open FiniteProjection

variable {k σ : Type} [Field k] [Fintype σ]

theorem eval_aeval_lin {r : ℕ} (t : Fin r → σ → k) (v : σ → k) (Q : MvPolynomial (Fin r) k) :
    eval v (aeval (fun i => lin (t i)) Q) = eval (fun i => ∑ j, t i j * v j) Q := by
  have h : (aeval v).comp (aeval fun i => lin (t i)) =
      (aeval (fun i => ∑ j, t i j * v j) : MvPolynomial (Fin r) k →ₐ[k] k) := by
    ext i
    rw [AlgHom.comp_apply, aeval_X, aeval_X, aeval_lin]
    rfl
  exact congrArg (fun f : MvPolynomial (Fin r) k →ₐ[k] k => f Q) h

/-- The codimension is a natural number. -/
theorem exists_height_add (p : Ideal (MvPolynomial σ k)) [hp : p.IsPrime] :
    ∃ r : ℕ, p.height + r = Fintype.card σ := by
  have h := Ideal.height_le_ringKrullDim_of_ne_top hp.ne_top
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add, Nat.card_eq_fintype_card] at h
  have h1 : p.height ≤ Fintype.card σ := by exact_mod_cast h
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp (h1.trans_lt (ENat.natCast_lt_top _)).ne
  rw [← hc] at h1 ⊢
  have h2 : c ≤ Fintype.card σ := by exact_mod_cast h1
  exact ⟨Fintype.card σ - c, by exact_mod_cast Nat.add_sub_cancel' h2⟩

variable [IsAlgClosed k]

theorem one_le_relDeg (n D : ℕ) : 1 ≤ relDeg n D := Nat.one_le_pow _ _ (Nat.succ_pos _)

omit [IsAlgClosed k] in
/-- A value of the relation of `exists_monic_relation`. -/
theorem eval_relation {r : ℕ} {p : Ideal (MvPolynomial σ k)} {t : Fin r → σ → k}
    {P : MvPolynomial σ k} {c : Polynomial (MvPolynomial (Fin r) k)}
    (h : ∑ i ∈ Finset.range (c.natDegree + 1), aeval (fun i => lin (t i)) (c.coeff i) * P ^ i ∈ p)
    {v : σ → k} (hv : v ∈ zeroLocus k p) :
    (c.map (eval fun i => ∑ j, t i j * v j)).IsRoot (eval v P) := by
  have h1 : eval v _ = 0 := hv _ h
  rw [map_sum] at h1
  rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, ← h1]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow, eval_aeval_lin]

/-- **Equations of bounded degree** for a minimal prime over equations of bounded degree. -/
theorem MinOver.cutBy {D : ℕ} {q : Ideal (MvPolynomial σ k)} [hq : q.IsPrime] (hh : IsHom q)
    (hD : MinOver D q) : CutBy (relDeg (Fintype.card σ) D) q := by
  intro v hv
  by_contra hvq
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hvq (zero_mem_zeroLocus hh)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  have hiq : X i ∉ q := fun h => hi (by
    simpa using hv _ h ((totalDegree_X (R := k) i).le.trans (one_le_relDeg _ _)))
  obtain ⟨r, hr⟩ := exists_height_add q
  obtain ⟨t, htA, ht⟩ := exists_forms_submodule (fun _ : Unit => q) (ann v) (fun _ w hw hL => by
    classical
    have h1 (j : σ) : v i * w j = v j * w i := by
      have h2 (x : σ → k) : ∑ a, (Pi.single j (v i) - Pi.single i (v j) : σ → k) a * x a =
          v i * x j - v j * x i := by
        simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
      have := hL (Pi.single j (v i) - Pi.single i (v j))
        (mem_ann.mpr (by rw [h2, mul_comm, sub_self]))
      rwa [h2, sub_eq_zero] at this
    by_cases hwi : w i = 0
    · funext j
      have h2 := h1 j
      rw [hwi, mul_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left hi
    · refine absurd ?_ hvq
      have : v = (v i / w i) • w := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, h1 j, mul_div_cancel_right₀ _ hwi]
      rw [this]
      exact hh.isCone w hw _) r
  have hN : NoZero q fun i : Fin r => t i := fun w hw h => by
    refine noZero_of_section hh (t := t) (m := r) (fun a ha => ?_) hw fun i hi => h ⟨i, hi⟩
    exact (ht r le_rfl () a ha).imp_right fun h => hr ▸ h
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · refine hiq ?_
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) q, mem_vanishingIdeal_iff]
    intro w hw
    simp [hN w hw fun i => i.elim0]
  obtain ⟨c, hcm, hcd, -, hch, hcq⟩ :=
    exists_monic_relation hh hD hr hr0 hN (isHomogeneous_X k i) hiq
  have hev := hv _ hcq ((totalDegree_finsetSum_le (d := c.natDegree) fun a ha => ?_).trans hcd)
  · have h0 : (fun a : Fin r => ∑ j, t a j * v j) = 0 := funext fun a => mem_ann.mp (htA a)
    rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, hcm.coeff_natDegree,
      map_one, one_mul, map_pow, eval_X] at hev
    · exact hi (eq_zero_of_pow_eq_zero hev)
    · intro a ha
      have ha := Finset.mem_range.mp ha
      rw [map_mul, eval_aeval_lin, h0]
      have h2 := aeval_smul_of_isHomogeneous (hch a ha.le) (0 : k) 0
      rw [zero_smul, one_mul, zero_pow (by omega), zero_mul] at h2
      have h3 : eval (0 : Fin r → k) (c.coeff a) = 0 := h2
      rw [h3, zero_mul]
  · have ha : a ≤ c.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    refine (totalDegree_mul _ _).trans ?_
    have h1 := (Masser.Hilbert.totalDegree_aeval_le
      (fun i : Fin r => (isHomogeneous_lin (t i)).totalDegree_le) (c.coeff a)).trans
        (hch a ha).totalDegree_le
    have h2 := (totalDegree_pow (X i : MvPolynomial σ k) a).trans
      (Nat.mul_le_mul_left a (totalDegree_X (R := k) i).le)
    omega

/-- The components of a bounded hypersurface section are cut out in bounded degree. -/
theorem CutBy.of_mem_minimalPrimes {D e : ℕ} {p q : Ideal (MvPolynomial σ k)} (hh : IsHom p)
    (hD : CutBy D p) {P : MvPolynomial σ k} (hP : P.IsHomogeneous e)
    (hq : q ∈ (p ⊔ Ideal.span {P}).minimalPrimes) :
    CutBy (relDeg (Fintype.card σ) (max D e)) q := by
  have hqp : q.IsPrime := hq.1.1
  refine MinOver.cutBy ((hh.sup_span hP).of_mem_minimalPrimes hq) ⟨⟨hqp, ?_⟩, ?_⟩
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨Q, rfl⟩
    exact Q.2.1
  · rintro a ⟨ha, hJa⟩ haq
    refine hq.2 ⟨ha, sup_le ?_ ?_⟩ haq
    · rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) a]
      intro Q hQ
      rw [mem_vanishingIdeal_iff]
      intro v hv
      refine hD v (fun R hR hd => hv R (hJa (Ideal.subset_span ⟨⟨R, ?_, ?_⟩, rfl⟩))) Q hQ
      · exact hq.1.2 (Ideal.mem_sup_left hR)
      · exact hd.trans (le_max_left _ _)
    · rw [Ideal.span_singleton_le_iff_mem]
      refine hJa (Ideal.subset_span ⟨⟨P, ?_, hP.totalDegree_le.trans (le_max_right _ _)⟩, rfl⟩)
      exact hq.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

/-- The bound for the number of components. -/
def numComp (n D e : ℕ) : ℕ := e * relDeg n D * (relDeg n D + 1) ^ n

/-- **Bounded number of components** of a hypersurface section. -/
theorem ncard_minimalPrimes_le {D e : ℕ} {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime]
    (hh : IsHom p) (hD : CutBy D p) {P : MvPolynomial σ k} (hP : P.IsHomogeneous e) (hPp : P ∉ p) :
    (p ⊔ Ideal.span {P}).minimalPrimes.ncard ≤ numComp (Fintype.card σ) D e := by
  classical
  set J := p ⊔ Ideal.span {P} with hJdef
  have hJh : IsHom J := hh.sup_span hP
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ J
  rcases J.minimalPrimes.eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
  · simp [h0]
  have hPJ : P ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hJht : p.height + 1 ≤ J.height := by
    rw [Ideal.height_eq_inf_minimalPrimes (I := J)]
    exact le_iInf₂ fun q hq => (height_of_mem_minimalPrimes hPp hq).ge
  obtain ⟨r', hr'⟩ := exists_height_add p
  -- the codimension is not maximal
  obtain ⟨r, rfl⟩ : ∃ r, r' = r + 1 := by
    refine ⟨r' - 1, ?_⟩
    by_contra h
    obtain rfl : r' = 0 := by omega
    have : q₀.IsPrime := hq₀.1.1
    obtain ⟨s, hs⟩ := exists_height_add q₀
    rw [height_of_mem_minimalPrimes hPp hq₀, ← hr'] at hs
    have h1 : p.height ≠ ⊤ := fun h => by simp [h] at hr'
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp h1
    rw [← hc] at hs
    have h2 : c + 1 + s = c + 0 := by exact_mod_cast hs
    omega
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨t, -, ht⟩ := exists_forms_submodule (fun b : Bool => if b then p else J) ⊤
    (fun _ w _ hL => by
      funext j
      simpa [Pi.single_apply] using hL (Pi.single j 1) trivial) (r + 1)
  -- the forms are finite on `p`, all but the last on `J`
  have hNJ (w : σ → k) (hw : w ∈ zeroLocus k J) (h : ∀ i < r, ∑ j, t i j * w j = 0) : w = 0 := by
    refine noZero_of_section hJh (t := t) (m := r) (fun a ha => ?_) hw h
    refine (ht r (by omega) false a ha).imp_right fun h => le_trans ?_ h
    rw [← hr', Nat.cast_succ, add_comm (r : ℕ∞), ← add_assoc]
    exact add_le_add_left hJht _
  let s : Fin (r + 1) → σ → k := Fin.cons (t r) fun i => t i
  have hs : NoZero p s := fun w hw h => by
    refine noZero_of_section hh (t := t) (m := r + 1) (fun a ha => ?_) hw fun i hi => ?_
    · exact (ht (r + 1) le_rfl true a ha).imp_right fun h => hr' ▸ h
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
      · have := h (Fin.succ ⟨i, h1⟩)
        simp only [s, Fin.cons_succ] at this
        exact this
      · simpa [s] using h 0
  have hsv (w : σ → k) : (fun i => ∑ j, s i j * w j) =
      Fin.cons (∑ j, t r j * w j) fun i : Fin r => ∑ j, t i j * w j := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [s]
  -- the relations of the coordinates and of `P`
  have hrel (j : σ) : ∃ c : Polynomial (MvPolynomial (Fin (r + 1)) k), c.Monic ∧
      c.natDegree ≤ relDeg (Fintype.card σ) D ∧ ∀ w ∈ zeroLocus k p, w j ≠ 0 →
        (c.map (eval fun i => ∑ j, s i j * w j)).IsRoot (w j) := by
    by_cases hj : X j ∈ p
    · exact ⟨1, Polynomial.monic_one, by simp, fun w hw h => absurd (by simpa using hw _ hj) h⟩
    · obtain ⟨c, h1, h2, -, -, h3⟩ :=
        exists_monic_relation hh hD.minOver hr' r.succ_pos hs (isHomogeneous_X k j) hj
      exact ⟨c, h1, h2, fun w hw _ => by simpa using eval_relation h3 hw⟩
  choose c hcm hcd hc using hrel
  obtain ⟨a, -, had, ha0, hah, haP⟩ := exists_monic_relation hh hD.minOver hr' r.succ_pos hs hP hPp
  set Q := finSuccEquiv k r (a.coeff 0) with hQdef
  have hQ0 : Q ≠ 0 := by simpa [Q] using ha0
  have hQd : Q.natDegree ≤ e * relDeg (Fintype.card σ) D := by
    rw [hQdef, natDegree_finSuccEquiv]
    refine ((degreeOf_le_totalDegree _ _).trans (hah 0 (Nat.zero_le _)).totalDegree_le).trans ?_
    exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans had)
  have hQroot (w : σ → k) (hw : w ∈ zeroLocus k J) :
      (Q.map (eval fun i : Fin r => ∑ j, t i j * w j)).IsRoot (∑ j, t r j * w j) := by
    have h1 := eval_relation haP (v := w) fun R hR => hw R (Ideal.mem_sup_left hR)
    have h2 : eval w P = 0 := hw P hPJ
    rw [h2, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hsv,
      eval_eq_eval_mv_eval'] at h1
    exact h1
  -- a point of each component, outside the others
  let S := hfin.toFinset
  have hSq (q : S) : q.1 ∈ J.minimalPrimes := hfin.mem_toFinset.mp q.2
  have hsep (q : S) : ∃ G ∉ q.1, ∀ q' : S, q' ≠ q → G ∈ q'.1 := by
    have hq : q.1.IsPrime := (hSq q).1.1
    have h1 (q' : S) : ∃ G ∉ q.1, q' ≠ q → G ∈ q'.1 := by
      by_cases h : q' = q
      · exact ⟨1, fun h1 => hq.ne_top ((Ideal.eq_top_iff_one _).mpr h1), fun h' => absurd h h'⟩
      · obtain ⟨G, hG, hG'⟩ := SetLike.not_le_iff_exists.mp fun hle : q'.1 ≤ q.1 =>
          h (Subtype.ext (le_antisymm hle ((hSq q).2 (hSq q').1 hle)))
        exact ⟨G, hG', fun _ => hG⟩
    choose G hG hG' using h1
    refine ⟨∏ q', G q', fun h => ?_, fun q' hq' => ?_⟩
    · obtain ⟨q', -, h⟩ := hq.prod_mem_iff.mp h
      exact hG q' h
    · exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem G (Finset.mem_univ q')) (hG' q' hq')
  choose G hGq hGq' using hsep
  have hover (q : S) : ∃ R : MvPolynomial (Fin r) k, R ≠ 0 ∧ ∀ μ : Fin r → k, eval μ R ≠ 0 →
      ∃ v ∈ zeroLocus k q.1, (∀ i : Fin r, ∑ j, t i j * v j = μ i) ∧ eval v (G q) ≠ 0 := by
    have hq : q.1.IsPrime := (hSq q).1.1
    refine exists_point_over (hJh.of_mem_minimalPrimes (hSq q)) ?_ (fun w hw h => ?_) (hGq q)
    · rw [height_of_mem_minimalPrimes hPp (hSq q), ← hr', Nat.cast_succ, add_comm (r : ℕ∞),
        ← add_assoc]
    · exact hNJ w (fun R hR => hw R ((hSq q).1.2 hR)) fun i hi => h ⟨i, hi⟩
  choose R hR0 hR using hover
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin r → k, eval μ (Q.leadingCoeff * ∏ q, R q) ≠ 0 := by
    by_contra! h
    have h0 : Q.leadingCoeff * ∏ q, R q = 0 := MvPolynomial.funext fun μ => by rw [h, map_zero]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ0)
      (Finset.prod_ne_zero_iff.mpr fun q _ => hR0 q) h0
  rw [map_mul, map_prod] at hμ
  have hμQ := left_ne_zero_of_mul hμ
  have hμR (q : S) := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hμ) q (Finset.mem_univ q)
  choose v hv hvμ hvG using fun q => hR q μ (hμR q)
  have hvinj : Function.Injective v := fun q q' h => by
    by_contra hne
    exact hvG q (by rw [h]; exact hv q' _ (hGq' q q' (Ne.symm hne)))
  -- the points of the fibre
  have hQμ : Q.map (eval μ) ≠ 0 := fun h => hμQ (by
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, h, Polynomial.coeff_zero])
  let A : Finset ((_ : k) × (σ → k)) := (Q.map (eval μ)).roots.toFinset.sigma fun x =>
    Fintype.piFinset fun j => insert 0
      ((c j).map (eval (Fin.cons x μ : Fin (r + 1) → k))).roots.toFinset
  have hmem (q : S) : (⟨∑ j, t r j * v q j, v q⟩ : (_ : k) × (σ → k)) ∈ A := by
    have hvJ : v q ∈ zeroLocus k J := fun R hR => hv q R ((hSq q).1.2 hR)
    have h1 : (fun i : Fin r => ∑ j, t i j * v q j) = μ := funext (hvμ q)
    refine Finset.mem_sigma.mpr ⟨?_, Fintype.mem_piFinset.mpr fun j => ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hQμ, ← h1]
      exact hQroot _ hvJ
    · by_cases hj : v q j = 0
      · exact Finset.mem_insert.mpr (.inl hj)
      · refine Finset.mem_insert_of_mem ?_
        rw [Multiset.mem_toFinset, Polynomial.mem_roots ((hcm j).map _).ne_zero, ← h1, ← hsv]
        exact hc j _ (fun R hR => hvJ R (Ideal.mem_sup_left hR)) hj
  have hcard : S.card ≤ A.card := by
    rw [← Fintype.card_coe S, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn (fun q => ⟨∑ j, t r j * v q j, v q⟩) (fun q _ => hmem q)
      fun q _ q' _ h => hvinj (eq_of_heq (Sigma.mk.inj h).2)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine hcard.trans ?_
  rw [Finset.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ ((relDeg (Fintype.card σ) D + 1) ^ Fintype.card σ)
    fun x _ => ?_).trans ?_
  · rw [Fintype.card_piFinset]
    refine (Finset.prod_le_pow_card _ _ _ fun j _ => ?_).trans_eq (by rw [Finset.card_univ])
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans ?_
    exact Polynomial.natDegree_map_le.trans (hcd j)
  · rw [smul_eq_mul, numComp]
    refine Nat.mul_le_mul_right _ ?_
    refine ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans ?_
    exact Polynomial.natDegree_map_le.trans hQd

end SectionConjecture.Phase2.MinimalProducts
