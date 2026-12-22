import Mathlib

/-!
# The counting step of draft Prop 4.4 (`prop:splitrank`)

In `R = 𝔽_p[Y, Z]` modulo the truncation ideal `I = (Y₁^{φ(p^b)}, Y_i^{p^b}, Z_j^{p^n})`, the draft
multiplies the leading form `P^{(n)} = ∑_j Z_j^{q_n} P_j` by every monomial with `Y`-exponents
below half their truncation orders and `Z`-exponents below `p^n / 3`, and observes:
"No term is lost, since `q_n + s + p^n/3 < p^n` and `s < φ(p^b)/2`. These products are
independent already in the polynomial ring since `P^{(n)} ≠ 0`."

We prove the general statement: if `P ≠ 0` and every monomial of `P` times every monomial of a
box stays below the truncation orders, then the products are linearly independent modulo the
truncation ideal. We also prove the nonvanishing of the leading form ("its summands have
disjoint supports").
-/

noncomputable section

namespace SectionConjecture

open MvPolynomial Finset

section General

variable {k σ : Type*} [Field k]

/-- The truncation ideal `(X_i ^ t_i)`. -/
def truncIdeal (t : σ → ℕ) : Ideal (MvPolynomial σ k) :=
  Ideal.span ((fun s => monomial s (1 : k)) '' Set.range fun i => Finsupp.single i (t i))

/-- The monomials below the truncation orders. -/
def belowTrunc (t : σ → ℕ) : Set (σ →₀ ℕ) := {ν | ∀ i, ν i < t i}

theorem eq_zero_of_mem_truncIdeal {t : σ → ℕ} {x : MvPolynomial σ k}
    (hx : x ∈ truncIdeal t) (hs : x ∈ restrictSupport k (belowTrunc t)) : x = 0 := by
  classical
  rw [truncIdeal, mem_ideal_span_monomial_image] at hx
  rw [mem_restrictSupport_iff] at hs
  by_contra h
  obtain ⟨ν, hν⟩ : x.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, support_eq_empty])
  obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hx ν hν
  have h1 := hle i
  have h2 := hs hν i
  simp only [Finsupp.single_eq_same] at h1
  omega

/-- **Counting step of Prop 4.4.** If `P ≠ 0` and every monomial of `P` plus every exponent in
`box` stays below the truncation orders `t`, then the classes of `P · X^μ`, `μ ∈ box`, are
linearly independent modulo `(X_i ^ t_i)`. -/
theorem linearIndependent_mul_monomial {P : MvPolynomial σ k} (hP : P ≠ 0)
    (box : Set (σ →₀ ℕ)) (t : σ → ℕ)
    (h : ∀ ν ∈ P.support, ∀ μ ∈ box, ∀ i, ν i + μ i < t i) :
    LinearIndependent k (fun μ : box =>
      Ideal.Quotient.mk (truncIdeal t) (P * monomial (μ : σ →₀ ℕ) 1)) := by
  classical
  have hinj : LinearMap.ker (LinearMap.mulLeft k P) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hP)
  have hli : LinearIndependent k (fun μ : box => P * monomial (μ : σ →₀ ℕ) (1 : k)) := by
    have h0 : LinearIndependent k (fun μ : box => (monomial (μ : σ →₀ ℕ) (1 : k))) := by
      have := (basisMonomials σ k).linearIndependent.comp (fun μ : box => (μ : σ →₀ ℕ))
        Subtype.val_injective
      simpa [Function.comp_def, coe_basisMonomials] using this
    have := h0.map' (LinearMap.mulLeft k P) hinj
    simpa [Function.comp_def] using this
  have hspan : Submodule.span k (Set.range fun μ : box => P * monomial (μ : σ →₀ ℕ) (1 : k)) ≤
      restrictSupport k (belowTrunc t) := by
    rw [Submodule.span_le]
    rintro _ ⟨μ, rfl⟩
    rw [SetLike.mem_coe, mem_restrictSupport_iff]
    intro x hx
    have hx' := support_mul P (monomial (μ : σ →₀ ℕ) (1 : k)) hx
    rw [Finset.mem_add] at hx'
    obtain ⟨ν, hν, μ', hμ', rfl⟩ := hx'
    obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hμ')
    intro i
    simpa using h ν hν μ μ.2 i
  have := hli.map (f := (Ideal.Quotient.mkₐ k (truncIdeal t)).toLinearMap) (by
    rw [Submodule.disjoint_def]
    intro x hx hker
    have hxI : x ∈ truncIdeal t := by
      simpa [Ideal.Quotient.eq_zero_iff_mem] using hker
    exact eq_zero_of_mem_truncIdeal hxI (hspan hx))
  simpa [Function.comp_def] using this

/-- The monomials below the truncation orders form a finite set when there are finitely many
variables. -/
theorem finite_belowTrunc [Finite σ] (t : σ → ℕ) : (belowTrunc t).Finite := by
  classical
  cases nonempty_fintype σ
  refine (((Fintype.piFinset fun i => Finset.range (t i)) : Set (σ → ℕ)).toFinite.image
    Finsupp.equivFunOnFinite.symm).subset ?_
  intro ν hν
  refine ⟨ν, ?_, Finsupp.equivFunOnFinite_symm_coe ν⟩
  simp only [belowTrunc, Set.mem_ofPred_eq] at hν
  simpa [Fintype.mem_piFinset] using hν

open Classical in
/-- The part of a polynomial below the truncation orders. -/
def truncPart (t : σ → ℕ) (x : MvPolynomial σ k) : MvPolynomial σ k :=
  ∑ ν ∈ x.support with ν ∈ belowTrunc t, monomial ν (x.coeff ν)

theorem truncPart_mem_restrictSupport (t : σ → ℕ) (x : MvPolynomial σ k) :
    truncPart t x ∈ restrictSupport k (belowTrunc t) := by
  classical
  exact Submodule.sum_mem _ fun ν hν =>
    (monomial_mem_restrictSupport (R := k)).mpr (Or.inl (Finset.mem_filter.mp hν).2)

/-- A polynomial is congruent modulo the truncation ideal to its part below the truncation
orders. -/
theorem sub_truncPart_mem_truncIdeal (t : σ → ℕ) (x : MvPolynomial σ k) :
    x - truncPart t x ∈ truncIdeal t := by
  classical
  have hx : x - truncPart t x =
      ∑ ν ∈ x.support with ν ∉ belowTrunc t, monomial ν (x.coeff ν) := by
    rw [sub_eq_iff_eq_add', truncPart]
    conv_lhs => rw [x.as_sum]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hx]
  refine Ideal.sum_mem _ fun ν hν => ?_
  have hν' := (Finset.mem_filter.mp hν).2
  simp only [belowTrunc, Set.mem_ofPred_eq, not_forall, not_lt] at hν'
  obtain ⟨i, hi⟩ := hν'
  rw [truncIdeal, mem_ideal_span_monomial_image]
  intro ν' hν''
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hν'')
  exact ⟨_, ⟨i, rfl⟩, Finsupp.single_le_iff.mpr hi⟩

/-- The truncated polynomial ring is finite dimensional. -/
theorem finite_quotient_truncIdeal [Finite σ] (t : σ → ℕ) :
    Module.Finite k (MvPolynomial σ k ⧸ truncIdeal t) := by
  classical
  let mk := (Ideal.Quotient.mkₐ k (truncIdeal (k := k) t)).toLinearMap
  have hfg : (restrictSupport k (belowTrunc t)).FG := by
    rw [restrictSupport_eq_span]
    exact Submodule.fg_span ((finite_belowTrunc t).image _)
  rw [Module.finite_def]
  convert hfg.map mk
  refine (eq_top_iff.mpr ?_).symm
  intro y _
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨truncPart t x, truncPart_mem_restrictSupport t x, ?_⟩
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  rw [Ideal.Quotient.eq, ← neg_sub]
  exact neg_mem (sub_truncPart_mem_truncIdeal t x)

/-- **Counting step of Prop 4.4, dimension form.** If every monomial of `P ≠ 0` plus every
exponent vector below `bd` stays below the truncation orders `t`, then the image of the
principal ideal `(P)` in the truncated polynomial ring has dimension at least `∏ bd`. -/
theorem prod_le_finrank_map_span [Fintype σ] {P : MvPolynomial σ k} (hP : P ≠ 0)
    (t bd : σ → ℕ) (h : ∀ ν ∈ P.support, ∀ i, ν i + bd i ≤ t i) :
    ∏ i, bd i ≤ Module.finrank k
      ((Ideal.map (Ideal.Quotient.mk (truncIdeal t)) (Ideal.span {P})).restrictScalars k) := by
  classical
  have := finite_quotient_truncIdeal (k := k) t
  let box : Finset (σ →₀ ℕ) :=
    (Fintype.piFinset fun i => Finset.range (bd i)).map Finsupp.equivFunOnFinite.symm.toEmbedding
  have hmem : ∀ μ ∈ box, ∀ i, μ i < bd i := by
    intro μ hμ i
    simp only [box, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
      Equiv.coe_toEmbedding] at hμ
    obtain ⟨g, hg, rfl⟩ := hμ
    simpa using hg i
  have hcard : box.card = ∏ i, bd i := by
    simp [box, Fintype.card_piFinset]
  have hli := linearIndependent_mul_monomial hP (box : Set (σ →₀ ℕ)) t (by
    intro ν hν μ hμ i
    have := h ν hν i
    have := hmem μ hμ i
    omega)
  have hspan := finrank_span_eq_card hli
  simp only [Finset.coe_sort_coe, Fintype.card_coe, hcard] at hspan
  rw [← hspan]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨μ, rfl⟩
  exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self P))

end General

section LeadingForm

variable {k α β : Type*} [Field k] [Fintype β]

/-- The leading form `P^{(n)} = ∑_j Z_j^q P_j` of the draft, with variables `Y = X ∘ inl` and
`Z = X ∘ inr`. -/
def leadingForm (q : ℕ) (P : β → MvPolynomial (α ⊕ β) k) : MvPolynomial (α ⊕ β) k :=
  ∑ j, X (Sum.inr j) ^ q * P j

theorem exponent_le_of_mem_support_leadingForm {q s : ℕ} {P : β → MvPolynomial (α ⊕ β) k}
    (hdeg : ∀ j, ∀ ν ∈ (P j).support, ∀ x, ν x ≤ s) {ν : α ⊕ β →₀ ℕ}
    (hν : ν ∈ (leadingForm q P).support) :
    (∀ i, ν (Sum.inl i) ≤ s) ∧ ∀ j, ν (Sum.inr j) ≤ q + s := by
  classical
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (support_sum hν)
  obtain ⟨a, ha, ν', hν', rfl⟩ := Finset.mem_add.mp (support_mul _ _ hj)
  rw [X_pow_eq_monomial] at ha
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset ha)
  refine ⟨fun i => ?_, fun j' => ?_⟩
  · simpa using hdeg j ν' hν' (Sum.inl i)
  · have := hdeg j ν' hν' (Sum.inr j')
    simp only [Finsupp.coe_add, Pi.add_apply]
    have : (Finsupp.single (Sum.inr j : α ⊕ β) q) (Sum.inr j') ≤ q := by
      rw [Finsupp.single_apply]; split_ifs <;> omega
    omega

/-- "Its summands have disjoint supports": the leading form is nonzero as soon as one `P_j` is,
provided the `P_j` have all exponents at most `s < q` (e.g. homogeneous of degree `s`). -/
theorem leadingForm_ne_zero {q s : ℕ} (hqs : s < q) {P : β → MvPolynomial (α ⊕ β) k}
    (hdeg : ∀ j, ∀ ν ∈ (P j).support, ∀ x, ν x ≤ s) (hne : ∃ j, P j ≠ 0) :
    leadingForm q P ≠ 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hne
  obtain ⟨ν₀, hν₀⟩ := ne_zero_iff.mp hj₀
  rw [ne_zero_iff]
  refine ⟨Finsupp.single (Sum.inr j₀) q + ν₀, ?_⟩
  rw [leadingForm, coeff_sum, Finset.sum_eq_single j₀]
  · rw [X_pow_eq_monomial, coeff_monomial_mul']
    simpa only [le_self_add, ↓reduceIte, one_mul, add_tsub_cancel_left] using hν₀
  · intro j _ hj
    rw [X_pow_eq_monomial, coeff_monomial_mul']
    split_ifs with hle
    · rw [one_mul]
      by_contra hc
      have := hdeg j _ (mem_support_iff.mpr hc) (Sum.inr j₀)
      simp [Ne.symm hj] at this
      omega
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem exponent_le_of_isHomogeneous {σ : Type*} {Q : MvPolynomial σ k} {s : ℕ}
    (hQ : Q.IsHomogeneous s) {ν : σ →₀ ℕ} (hν : ν ∈ Q.support) (x : σ) : ν x ≤ s := by
  classical
  have h : Finsupp.degree ν = s := by
    rw [Finsupp.degree_eq_weight_one]; exact hQ (mem_support_iff.mp hν)
  rw [← h]
  exact Finsupp.le_degree x ν

end LeadingForm

section Instance

variable {k α β : Type*} [Field k] [Fintype α] [Fintype β]

/-- The truncation orders of the draft: `Y_i ↦ tY i`, `Z_j ↦ N`. -/
def splitTrunc (tY : α → ℕ) (N : ℕ) : α ⊕ β → ℕ := Sum.elim tY fun _ => N

/-- The image `\overline{P^{(n)} R}` of the principal ideal of the leading form in
`R / I`. -/
def leadingImage (tY : α → ℕ) (N q : ℕ) (P : β → MvPolynomial (α ⊕ β) k) :
    Submodule k (MvPolynomial (α ⊕ β) k ⧸ truncIdeal (splitTrunc tY N)) :=
  (Ideal.map (Ideal.Quotient.mk _) (Ideal.span {leadingForm q P})).restrictScalars k

/-- **Prop 4.4, counting step (draft form).** Multiply `P^{(n)}` by every monomial with
`Y`-exponents below half their truncation orders and `Z`-exponents below `N / 3`. Since
`q + s + N/3 < N` (from `3q ≤ N` and `s < q`) and `s < tY/2`, no term is lost, and the products are independent. -/
theorem card_box_le_finrank_leadingImage {q s : ℕ} (hqs : s < q)
    {P : β → MvPolynomial (α ⊕ β) k}
    (hdeg : ∀ j, ∀ ν ∈ (P j).support, ∀ x, ν x ≤ s) (hne : ∃ j, P j ≠ 0)
    (tY : α → ℕ) (N : ℕ) (hY : ∀ i, 2 * s < tY i) (hq : 3 * q ≤ N) :
    (∏ i, (tY i + 1) / 2) * ((N + 2) / 3) ^ Fintype.card β ≤
      Module.finrank k (leadingImage tY N q P) := by
  classical
  have key := prod_le_finrank_map_span (leadingForm_ne_zero hqs hdeg hne) (splitTrunc tY N)
    (Sum.elim (fun i => (tY i + 1) / 2) fun _ => (N + 2) / 3) (by
      intro ν hν x
      obtain ⟨h1, h2⟩ := exponent_le_of_mem_support_leadingForm hdeg hν
      rcases x with i | j
      · have := h1 i; have := hY i
        simp only [Sum.elim_inl, splitTrunc]
        omega
      · have := h2 j
        simp only [Sum.elim_inr, splitTrunc]
        omega)
  unfold leadingImage
  simpa [Fintype.prod_sum_type, Finset.prod_const] using key

/-- **Prop 4.4, counting step with the draft's truncation orders.** With `p ≥ 3` (the draft has
`p > 2g ≥ 4`, splitlocal.tex l.7), `b < n`,
`q = p^{n-1}`, `N = p^n` and `Y`-truncations `tY i ∈ [p^b/2, ...]` (e.g. `φ(p^b)` and `p^b`)
exceeding `2s`, the dimension of `\overline{P^{(n)} R}` is at least
`p^{cb + fn} / (4^c 3^f)`, a constant independent of `b` and `n`. -/
theorem pow_le_finrank_leadingImage {p b n s : ℕ} (hp : 3 ≤ p) (hbn : b < n)
    (hsb : 2 * s < p ^ b) {P : β → MvPolynomial (α ⊕ β) k}
    (hdeg : ∀ j, ∀ ν ∈ (P j).support, ∀ x, ν x ≤ s) (hne : ∃ j, P j ≠ 0)
    (tY : α → ℕ) (hY : ∀ i, 2 * s < tY i ∧ p ^ b ≤ 2 * tY i) :
    p ^ (b * Fintype.card α) * p ^ (n * Fintype.card β) ≤
      4 ^ Fintype.card α * 3 ^ Fintype.card β *
        Module.finrank k (leadingImage tY (p ^ n) (p ^ (n - 1)) P) := by
  have hpb : p ^ b ≤ p ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpn : 3 * p ^ (n - 1) ≤ p ^ n := by
    have : p ^ n = p * p ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; exact Nat.mul_le_mul_right _ hp
  have key := card_box_le_finrank_leadingImage (q := p ^ (n - 1)) (s := s) (by omega) hdeg hne
    tY (p ^ n) (fun i => (hY i).1) hpn
  have hYb : p ^ (b * Fintype.card α) ≤ 4 ^ Fintype.card α * ∏ i, (tY i + 1) / 2 := by
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i _ => ?_
    have := (hY i).2
    omega
  have hZ : p ^ (n * Fintype.card β) ≤ 3 ^ Fintype.card β * ((p ^ n + 2) / 3) ^ Fintype.card β := by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  calc p ^ (b * Fintype.card α) * p ^ (n * Fintype.card β)
      ≤ (4 ^ Fintype.card α * ∏ i, (tY i + 1) / 2) *
          (3 ^ Fintype.card β * ((p ^ n + 2) / 3) ^ Fintype.card β) :=
        Nat.mul_le_mul hYb hZ
    _ = 4 ^ Fintype.card α * 3 ^ Fintype.card β *
          ((∏ i, (tY i + 1) / 2) * ((p ^ n + 2) / 3) ^ Fintype.card β) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ key

end Instance

end SectionConjecture

end

