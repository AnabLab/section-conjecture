import Mathlib
import SectionConjecture.Valuation.Chevalley

/-!
# Base change of a geometric point

For draft Lemma 9.3 (`lem:fibre`) and Corollary 9.4 (`cor:full`), a geometric point of a
curve extends to a larger field of constants. We specialize the coefficients of a putative
relation to show that the extended maximal ideal is proper. Chevalley's theorem then gives
a prolongation. Reducing the coefficients of a finite sum at a dominant term shows that
any two prolongations trivial on the new constants agree on the compositum.
-/

noncomputable section

namespace SectionConjecture.GeometricBaseChange

open scoped IntermediateField

variable {κ κ' L L' : Type} [Field κ] [Field κ'] [Field L] [Field L'] [Algebra κ L]
  [Algebra κ' L'] (i : κ →+* κ') (e : L →+* L')

/-! ### Spans of images -/

variable (κ') in
private theorem mul_mem_span {S T U : Set L} (h : ∀ s ∈ S, ∀ t ∈ T, s * t ∈ U) {x y : L'}
    (hx : x ∈ Submodule.span κ' (e '' S)) (hy : y ∈ Submodule.span κ' (e '' T)) :
    x * y ∈ Submodule.span κ' (e '' U) := by
  have hxy := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at hxy
  refine Submodule.span_mono ?_ hxy
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨s * t, h s hs t ht, map_mul e s t⟩

variable (κ') in
/-- The span over the large constants of the image of a subring, as a subring. -/
private def spanSubring (S : Subring L) : Subring L' where
  carrier := Submodule.span κ' (e '' (S : Set L))
  mul_mem' hx hy := mul_mem_span κ' e (fun _ hs _ ht => S.mul_mem hs ht) hx hy
  one_mem' := Submodule.subset_span ⟨1, S.one_mem, map_one e⟩
  add_mem' hx hy := add_mem hx hy
  zero_mem' := zero_mem _
  neg_mem' hx := neg_mem hx

variable (κ') in
private theorem algebraMap_mem_spanSubring (S : Subring L) (c : κ') :
    algebraMap κ' L' c ∈ spanSubring κ' e S := by
  change algebraMap κ' L' c ∈ Submodule.span κ' (e '' (S : Set L))
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, S.one_mem, map_one e⟩)

/-! ### Specialization of constants -/

private theorem exists_algHom_base (κ B : Type) [Field κ] [IsAlgClosed κ] [CommRing B]
    [Nontrivial B] [Algebra κ B] [Algebra.FiniteType κ B] : Nonempty (B →ₐ[κ] κ) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing κ (B ⧸ m)
  exact ⟨(IsAlgClosed.lift : B ⧸ m →ₐ[κ] κ).comp (Ideal.Quotient.mkₐ κ m)⟩

/-- A relation `∑ cⱼ e(mⱼ) = 1` over the large constants specializes to one over the small
algebraically closed constants, as needed for the base change in draft Lemma 9.3
(`lem:fibre`). -/
theorem exists_specialization [IsAlgClosed κ] [IsAlgClosed L]
    (hi : (algebraMap κ' L').comp i = e.comp (algebraMap κ L))
    (htr : Algebra.trdeg κ L = 1) {z : L} (hz : Transcendental κ' (e z)) {n : ℕ}
    (c : Fin n → κ') (m : Fin n → L) (h : ∑ j, algebraMap κ' L' (c j) * e (m j) = 1) :
    ∃ d : Fin n → κ, ∑ j, algebraMap κ L (d j) * m j = 1 := by
  let : Algebra κ κ' := i.toAlgebra
  let A := Algebra.adjoin κ (Set.range c)
  have : Algebra.FiniteType κ A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range c)
  obtain ⟨φ⟩ := exists_algHom_base κ A
  let c' (j : Fin n) : A := ⟨c j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  -- `θ` embeds `A[X]` by `X ↦ e z`. The map `η` specializes the coefficients and sends `X ↦ z`
  let θ : Polynomial A →+* L' :=
    Polynomial.eval₂RingHom ((algebraMap κ' L').comp A.val.toRingHom) (e z)
  let η : Polynomial A →+* L :=
    Polynomial.eval₂RingHom ((algebraMap κ L).comp φ.toRingHom) z
  have hθ : Function.Injective θ := (injective_iff_map_eq_zero θ).mpr fun p hp => by
    have h1 : Polynomial.aeval (R := κ') (e z) (p.map A.val.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hp
    have h2 := (map_eq_zero_iff _ (transcendental_iff_injective.mp hz)).mp h1
    exact (Polynomial.map_eq_zero_iff (f := A.val.toRingHom) Subtype.val_injective).mp h2
  let r : Polynomial A ≃+* θ.range := RingEquiv.ofBijective θ.rangeRestrict
    ⟨fun a b hab => hθ (congrArg Subtype.val hab), θ.rangeRestrict_surjective⟩
  obtain ⟨Z, hRZ, ψ, hψ, hunit⟩ :=
    SectionConjecture.ValuationSubring.exists_extend θ.range (η.comp r.symm.toRingHom)
  have hψθ (p : Polynomial A) : ψ ⟨θ p, hRZ ⟨p, rfl⟩⟩ = η p :=
    (hψ (r p)).trans (congrArg η (r.symm_apply_apply p))
  have hθq (q : Polynomial κ) :
      θ (q.map (algebraMap κ A)) = e (Polynomial.aeval z q) := by
    have hc : ((algebraMap κ' L').comp A.val.toRingHom).comp (algebraMap κ A) =
        e.comp (algebraMap κ L) := by
      rw [← hi]
      exact RingHom.ext fun _ => rfl
    change Polynomial.eval₂ _ _ (q.map _) = e (Polynomial.eval₂ _ _ q)
    rw [Polynomial.eval₂_map, hc, Polynomial.hom_eval₂]
    rfl
  have hηq (q : Polynomial κ) : η (q.map (algebraMap κ A)) = Polynomial.aeval z q := by
    have hc : ((algebraMap κ L).comp φ.toRingHom).comp (algebraMap κ A) = algebraMap κ L :=
      RingHom.ext fun a => congrArg (algebraMap κ L) (φ.commutes a)
    change Polynomial.eval₂ _ _ (q.map _) = Polynomial.eval₂ _ _ q
    rw [Polynomial.eval₂_map, hc]
    rfl
  have hqZ (q : Polynomial κ) : e (Polynomial.aeval z q) ∈ Z := by
    rw [← hθq q]
    exact hRZ ⟨_, rfl⟩
  have hψq (q : Polynomial κ) :
      ψ ⟨e (Polynomial.aeval z q), hqZ q⟩ = Polynomial.aeval z q :=
    (congrArg ψ (Subtype.ext (hθq q).symm)).trans ((hψθ _).trans (hηq q))
  -- `Z` contains `e(κ(z))`, hence `e(L)`
  have hzκ : Transcendental κ z := fun ha => hz (ha.ringHom_of_comp_eq i e i.injective hi)
  let V := Z.comap e
  have hinv (q : Polynomial κ) : (Polynomial.aeval z q)⁻¹ ∈ V := by
    by_cases hq : q = 0
    · rw [hq, map_zero, inv_zero]
      exact V.zero_mem
    have hne : Polynomial.aeval z q ≠ 0 := fun h0 =>
      hq ((map_eq_zero_iff _ (transcendental_iff_injective.mp hzκ)).mp h0)
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp
      (hunit ⟨e (Polynomial.aeval z q), hqZ q⟩ (by rw [hψq]; exact hne))
    have hw' : e (Polynomial.aeval z q) * (w : L') = 1 := congrArg Subtype.val hw
    change e (Polynomial.aeval z q)⁻¹ ∈ Z
    rw [map_inv₀, ← eq_inv_of_mul_eq_one_right hw']
    exact w.2
  have hfield : ∀ a ∈ κ⟮z⟯, a ∈ V := by
    intro a ha
    obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff κ a).mp ha
    rw [div_eq_mul_inv]
    exact V.mul_mem _ _ (hqZ p) (hinv q)
  have halg : Algebra.IsAlgebraic κ⟮z⟯ L := by
    have hb : IsTranscendenceBasis κ (fun _ : Unit ↦ z) :=
      (algebraicIndependent_unique_type_iff.mpr
        hzκ).isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [htr]; simp)
    have := hb.isAlgebraic_field
    rwa [Set.range_const] at this
  have hV (y : L) : y ∈ V := by
    let g : κ⟮z⟯ →+* V.toSubring :=
      (algebraMap κ⟮z⟯ L).codRestrict V.toSubring fun a => hfield a a.2
    have := IsIntegral.map_of_comp_eq g (RingHom.id L) (RingHom.ext fun _ => rfl)
      (halg.isAlgebraic y).isIntegral
    exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring this
  -- apply `ψ` to the relation
  let ε : L →+* Z := e.codRestrict Z.toSubring fun y => hV y
  let σ : L →+* L := ψ.comp ε
  have hσκ (a : κ) : σ (algebraMap κ L a) = algebraMap κ L a := by
    have h1 := hψq (Polynomial.C a)
    simp only [Polynomial.aeval_C] at h1
    exact h1
  let γ (j : Fin n) : Z := ⟨θ (Polynomial.C (c' j)), hRZ ⟨_, rfl⟩⟩
  have hγv (j : Fin n) : (γ j : L') = algebraMap κ' L' (c j) := by
    change Polynomial.eval₂ _ _ (Polynomial.C _) = _
    rw [Polynomial.eval₂_C]
    rfl
  have hγ (j : Fin n) : ψ (γ j) = algebraMap κ L (φ (c' j)) := by
    refine (hψθ (Polynomial.C (c' j))).trans ?_
    change Polynomial.eval₂ _ _ (Polynomial.C _) = _
    rw [Polynomial.eval₂_C]
    rfl
  have hrel : ∑ j, γ j * ε (m j) = 1 := by
    apply Subtype.val_injective
    change Z.subtype (∑ j, γ j * ε (m j)) = 1
    rw [map_sum, ← h]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * e (m j)) (hγv j)
  have hrel' := congrArg ψ hrel
  rw [map_sum, map_one] at hrel'
  refine ⟨fun j => φ (c' j), σ.injective ?_⟩
  rw [map_one, map_sum, ← hrel']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, hγ, hσκ]
  rfl

/-- **Existence of the lift**, draft Lemma 9.3 (`lem:fibre`). -/
theorem exists_valuationSubring_comap_eq [IsAlgClosed κ] [IsAlgClosed L]
    (hi : (algebraMap κ' L').comp i = e.comp (algebraMap κ L))
    (htr : Algebra.trdeg κ L = 1) {z : L} (hz : Transcendental κ' (e z))
    (W : ValuationSubring L) (hW : ∀ a : κ, algebraMap κ L a ∈ W) :
    ∃ Z : ValuationSubring L', Z.comap e = W ∧ ∀ c : κ', algebraMap κ' L' c ∈ Z := by
  let m : Set L := {x | W.valuation x < 1}
  let R := spanSubring κ' e W.toSubring
  let I : Ideal R :=
    { carrier := {r | (r : L') ∈ Submodule.span κ' (e '' m)}
      add_mem' := fun {a b} ha hb ↦ by
        change (a : L') + (b : L') ∈ Submodule.span κ' (e '' m)
        exact (Submodule.span κ' (e '' m)).add_mem ha hb
      zero_mem' := zero_mem (Submodule.span κ' (e '' m))
      smul_mem' := fun r x hx => mul_mem_span κ' e (fun s hs t ht => by
        change W.valuation (s * t) < 1
        rw [map_mul]
        exact lt_of_le_of_lt
          (mul_le_of_le_one_left' ((W.valuation_le_one_iff s).mpr hs)) ht) r.2 hx }
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : L') ∈ Submodule.span κ' (e '' m) := (Ideal.eq_top_iff_one I).mp h
    obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp h1
    have hg' : ∀ j, ∃ x ∈ m, e x = g j := fun j => (g j).2
    choose a ha hea using hg'
    obtain ⟨d, hd⟩ := exists_specialization i e hi htr hz c a
      (by simpa only [hea, Algebra.smul_def] using hg)
    have hlt : W.valuation (∑ j, algebraMap κ L (d j) * a j) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt
        (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).mpr (hW _))) (ha j)
    rw [hd, map_one] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨Q, hQ, hIQ⟩ := Ideal.exists_le_maximal I hI
  let : Field (R ⧸ Q) := Ideal.Quotient.field Q
  obtain ⟨Z, hRZ, ψ, hψ, -⟩ := SectionConjecture.ValuationSubring.exists_extend R
    ((algebraMap (R ⧸ Q) (AlgebraicClosure (R ⧸ Q))).comp (Ideal.Quotient.mk Q))
  have hWR : ∀ x ∈ W, e x ∈ R := fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
  have hψ0 (x : L) (hxW : x ∈ W) (hx : W.valuation x < 1) :
      ψ ⟨e x, hRZ (hWR x hxW)⟩ = 0 := by
    let r : R := ⟨e x, hWR x hxW⟩
    have hr : r ∈ I := Submodule.subset_span ⟨x, hx, rfl⟩
    refine (hψ r).trans ?_
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hIQ hr), map_zero]
  refine ⟨Z, ?_, fun c => hRZ (algebraMap_mem_spanSubring κ' e W.toSubring c)⟩
  ext x
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hx => ?_, fun hx => hRZ (hWR x hx)⟩
  by_contra hxW
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hxW W.zero_mem
  have hlt : W.valuation x⁻¹ < 1 := by
    rw [← W.valuation_le_one_iff, not_le] at hxW
    refine (one_lt_inv_iff₀.mp ?_).2
    rwa [map_inv₀, inv_inv]
  have hinv : x⁻¹ ∈ W := (W.valuation_le_one_iff _).mp hlt.le
  have h1 : (⟨e x⁻¹, hRZ (hWR _ hinv)⟩ : Z) * ⟨e x, hx⟩ = 1 := Subtype.ext (by
    change e x⁻¹ * e x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one])
  have h2 := congrArg ψ h1
  rw [map_mul, hψ0 _ hinv hlt, zero_mul, map_one] at h2
  exact zero_ne_one h2

/-! ### Uniqueness on the compositum -/

private theorem valuation_le_iff_div_mem {M : Type} [Field M] (V : ValuationSubring M)
    {a b : M} (hb : b ≠ 0) : V.valuation a ≤ V.valuation b ↔ a / b ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).mpr hb)]

variable {e} {C : Subfield L} {W : ValuationSubring L} {Z : ValuationSubring L'}

private theorem valuation_map_le_iff (hZ : ∀ x ∈ C, e x ∈ Z ↔ x ∈ W) {a b : L}
    (ha : a ∈ C) (hb : b ∈ C) (hb0 : b ≠ 0) :
    Z.valuation (e a) ≤ Z.valuation (e b) ↔ W.valuation a ≤ W.valuation b := by
  rw [valuation_le_iff_div_mem Z ((map_ne_zero e).mpr hb0), valuation_le_iff_div_mem W hb0,
    ← map_div₀, hZ _ (div_mem ha hb)]

private theorem valuation_map_lt (hZ : ∀ x ∈ C, e x ∈ Z ↔ x ∈ W) {a b : L}
    (ha : a ∈ C) (hb : b ∈ C) (h : W.valuation a < W.valuation b) :
    Z.valuation (e a) < Z.valuation (e b) := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at h
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [map_zero, map_zero]
    exact (Valuation.pos_iff _).mpr ((map_ne_zero e).mpr hb0)
  · rw [← not_le, valuation_map_le_iff hZ hb ha ha0, not_le]
    exact h

private theorem valuation_algebraMap_eq_one (hZ : ∀ c : κ', algebraMap κ' L' c ∈ Z)
    {c : κ'} (hc : c ≠ 0) : Z.valuation (algebraMap κ' L' c) = 1 := by
  refine le_antisymm ((Z.valuation_le_one_iff _).mpr (hZ c)) ?_
  have h := (Z.valuation_le_one_iff _).mpr (hZ c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).mpr
    ((map_ne_zero (algebraMap κ' L')).mpr hc))] at h

/-- A nonzero combination `∑ cⱼ e(aⱼ)` has the valuation of `e b` for one `b ∈ C`, the same
for every prolongation trivial on the constants. Subtract constant multiples of a term of
largest valuation, and induct if its total coefficient vanishes. -/
private theorem exists_dominant_term
    (hi : (algebraMap κ' L').comp i = e.comp (algebraMap κ L))
    (hC : ∀ a : κ, algebraMap κ L a ∈ C)
    (hres : ∀ x ∈ W, ∃ a : κ, W.valuation (x - algebraMap κ L a) < 1)
    {ι : Type} (c : ι → κ') (s : Finset ι) : ∀ a : ι → L, (∀ j ∈ s, a j ∈ C) →
      ∑ j ∈ s, algebraMap κ' L' (c j) * e (a j) = 0 ∨
      ∃ b ∈ C, b ≠ 0 ∧ ∀ Z : ValuationSubring L', (∀ c : κ', algebraMap κ' L' c ∈ Z) →
        (∀ x ∈ C, e x ∈ Z ↔ x ∈ W) →
        Z.valuation (∑ j ∈ s, algebraMap κ' L' (c j) * e (a j)) = Z.valuation (e b) := by
  classical
  have hi' (x : κ) : e (algebraMap κ L x) = algebraMap κ' L' (i x) :=
    (RingHom.congr_fun hi x).symm
  induction s using Finset.strongInduction with
  | H s ih =>
    intro a ha
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact .inl Finset.sum_empty
    obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j => W.valuation (a j)) hs
    by_cases hak : a k = 0
    · refine .inl (Finset.sum_eq_zero fun j hj => ?_)
      have h0 : a j = 0 := by simpa [hak] using hmax j hj
      rw [h0, map_zero, mul_zero]
    have hdiv : ∀ j ∈ s, ∃ d : κ, W.valuation (a j / a k - algebraMap κ L d) < 1 :=
      fun j hj => hres _ ((valuation_le_iff_div_mem W hak).mp (hmax j hj))
    choose! d hd using hdiv
    let a' : ι → L := fun j => a j - algebraMap κ L (d j) * a k
    have ha'C : ∀ j ∈ s.erase k, a' j ∈ C := fun j hj =>
      sub_mem (ha j (Finset.mem_of_mem_erase hj)) (mul_mem (hC _) (ha k hk))
    have ha'lt : ∀ j ∈ s.erase k, W.valuation (a' j) < W.valuation (a k) := fun j hj => by
      have h2 : a' j = (a j / a k - algebraMap κ L (d j)) * a k := by
        simp only [a', sub_mul, div_mul_cancel₀ _ hak]
      rw [h2, map_mul]
      exact mul_lt_of_lt_one_left ((Valuation.pos_iff _).mpr hak)
        (hd j (Finset.mem_of_mem_erase hj))
    let D : κ' := c k + ∑ j ∈ s.erase k, c j * i (d j)
    have hsum : ∑ j ∈ s, algebraMap κ' L' (c j) * e (a j) = algebraMap κ' L' D * e (a k) +
        ∑ j ∈ s.erase k, algebraMap κ' L' (c j) * e (a' j) := by
      rw [← Finset.add_sum_erase s _ hk]
      simp only [D, a', map_add, map_sum, map_mul, map_sub, hi', add_mul, Finset.sum_mul,
        mul_sub, Finset.sum_sub_distrib, mul_assoc]
      ring
    rw [hsum]
    by_cases hD : D = 0
    · rw [hD, map_zero, zero_mul, zero_add]
      exact ih _ (Finset.erase_ssubset hk) a' ha'C
    refine .inr ⟨a k, ha k hk, hak, fun Z hZκ hZ => ?_⟩
    have hmul : Z.valuation (algebraMap κ' L' D * e (a k)) = Z.valuation (e (a k)) := by
      rw [map_mul, valuation_algebraMap_eq_one hZκ hD, one_mul]
    have hlt : Z.valuation (∑ j ∈ s.erase k, algebraMap κ' L' (c j) * e (a' j)) <
        Z.valuation (algebraMap κ' L' D * e (a k)) := by
      rw [hmul]
      refine Valuation.map_sum_lt _
        ((Valuation.pos_iff _).mpr ((map_ne_zero e).mpr hak)).ne' fun j hj => ?_
      rw [map_mul]
      exact lt_of_le_of_lt
        (mul_le_of_le_one_left' ((Z.valuation_le_one_iff _).mpr (hZκ _)))
        (valuation_map_lt hZ (ha'C j hj) (ha k hk) (ha'lt j hj))
    rw [Z.valuation.map_add_eq_of_lt_left hlt, hmul]

/-- **Uniqueness of the lift**, draft Lemma 9.3 (`lem:fibre`). Prolongations trivial on the
large constants agree on the compositum. -/
theorem mem_iff_mem_of_mem_sup
    (hi : (algebraMap κ' L').comp i = e.comp (algebraMap κ L))
    (hC : ∀ a : κ, algebraMap κ L a ∈ C)
    (hres : ∀ x ∈ W, ∃ a : κ, W.valuation (x - algebraMap κ L a) < 1)
    {Z Z' : ValuationSubring L'} (hZκ : ∀ c : κ', algebraMap κ' L' c ∈ Z)
    (hZ'κ : ∀ c : κ', algebraMap κ' L' c ∈ Z') (hZ : ∀ x ∈ C, e x ∈ Z ↔ x ∈ W)
    (hZ' : ∀ x ∈ C, e x ∈ Z' ↔ x ∈ W) {x : L'}
    (hx : x ∈ C.map e ⊔ (algebraMap κ' L').fieldRange) : x ∈ Z ↔ x ∈ Z' := by
  have hval : ∀ y ∈ spanSubring κ' e C.toSubring, y = 0 ∨ ∃ b ∈ C, b ≠ 0 ∧
      ∀ Z : ValuationSubring L', (∀ c : κ', algebraMap κ' L' c ∈ Z) →
        (∀ x ∈ C, e x ∈ Z ↔ x ∈ W) → Z.valuation y = Z.valuation (e b) := by
    intro y hy
    obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.mp hy
    have hg : ∀ j, ∃ x ∈ C, e x = g j := fun j => (g j).2
    choose a ha hea using hg
    have := exists_dominant_term i hi hC hres f Finset.univ a fun j _ => ha j
    simpa only [hea, Algebra.smul_def] using this
  have hle : Subring.closure ((C.map e : Set L') ∪ ((algebraMap κ' L').fieldRange : Set L')) ≤
      spanSubring κ' e C.toSubring := by
    refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := Subfield.mem_map.mp hy
      exact Submodule.subset_span ⟨w, hw, rfl⟩
    · rintro _ ⟨c, rfl⟩
      exact algebraMap_mem_spanSubring κ' e C.toSubring c
  have hx' : x ∈ Subfield.closure
      ((C.map e : Set L') ∪ ((algebraMap κ' L').fieldRange : Set L')) :=
    (sup_le (fun _ hy => Subfield.subset_closure (.inl hy))
      (fun _ hy => Subfield.subset_closure (.inr hy)) :
        C.map e ⊔ (algebraMap κ' L').fieldRange ≤ _) hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.mp hx'
  rcases hval z (hle hz) with rfl | ⟨b, hb, hb0, hvb⟩
  · simp only [div_zero, zero_mem]
  rcases hval y (hle hy) with rfl | ⟨a, ha, -, hva⟩
  · simp only [zero_div, zero_mem]
  have key (V : ValuationSubring L') (hVκ : ∀ c : κ', algebraMap κ' L' c ∈ V)
      (hV : ∀ x ∈ C, e x ∈ V ↔ x ∈ W) : y / z ∈ V ↔ W.valuation a ≤ W.valuation b := by
    have hz0 : z ≠ 0 := by
      intro h
      have h1 := hvb V hVκ hV
      rw [h, map_zero] at h1
      exact ((Valuation.pos_iff _).mpr ((map_ne_zero e).mpr hb0)).ne h1
    rw [← valuation_le_iff_div_mem V hz0, hva V hVκ hV, hvb V hVκ hV,
      valuation_map_le_iff hV ha hb hb0]
  rw [key Z hZκ hZ, key Z' hZ'κ hZ']

end SectionConjecture.GeometricBaseChange
