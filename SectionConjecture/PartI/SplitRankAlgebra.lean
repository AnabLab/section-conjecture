import SectionConjecture.PartI.SplitRank

/-!
# Algebra for draft Prop 4.4 (`prop:splitrank`)

The pure algebra in the proof of `prop:splitrank` (`layer.tex` l.124–194), over `𝔽_p` in
the truncated polynomial ring `𝔽_p[X] / (X_i ^ t_i)`.

* `degFil e`: the polynomials with all monomials of total degree at least `e`, and the
  filtration `fil t e = degFil e ⊔ truncIdeal t` of the truncated ring.
* `linearIndependent_of_leading`: "Their corresponding outputs are independent by considering
  the least degree in any relation" (`layer.tex` l.191–193).
* `dickson` and `monomial_mem_span_invariant`: the module generators of `𝔽_p[X]` over the
  `p^l`-th powers of the invariants of `GL_d(𝔽_p)` (`layer.tex` l.153–166).
* `finrank_leading_le`: the first inequality of `layer.tex` l.168–173.
-/

noncomputable section

namespace SectionConjecture.PartI.SplitRank

open MvPolynomial Finset

section Filtration

variable {k σ : Type*} [Field k]

/-- The polynomials all of whose monomials have total degree at least `e`. -/
def degFil (e : ℕ) : Ideal (MvPolynomial σ k) where
  carrier := {x | ∀ ν ∈ x.support, e ≤ ν.degree}
  add_mem' := by
    classical
    intro a b ha hb ν hν
    rcases Finset.mem_union.mp (support_add hν) with h | h
    exacts [ha ν h, hb ν h]
  zero_mem' := by simp
  smul_mem' := by
    classical
    intro c x hx ν hν
    obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul c x hν)
    rw [map_add]
    exact le_add_left (hx b hb)

theorem mem_degFil {e : ℕ} {x : MvPolynomial σ k} :
    x ∈ degFil e ↔ ∀ ν ∈ x.support, e ≤ ν.degree := Iff.rfl

theorem degFil_mul_le (a b : ℕ) :
    degFil (σ := σ) (k := k) a * degFil b ≤ degFil (a + b) := by
  classical
  rw [Ideal.mul_le]
  intro x hx y hy ν hν
  obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (support_mul x y hν)
  rw [map_add]
  exact add_le_add (hx α hα) (hy β hβ)

theorem degFil_antitone {a b : ℕ} (h : a ≤ b) :
    degFil (σ := σ) (k := k) b ≤ degFil a :=
  fun _ hx ν hν => h.trans (hx ν hν)

theorem degFil_zero : degFil (σ := σ) (k := k) 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ => Nat.zero_le _

theorem mem_degFil_of_isHomogeneous {e : ℕ} {x : MvPolynomial σ k} (hx : x.IsHomogeneous e) :
    x ∈ degFil e := by
  intro ν hν
  have := hx (mem_support_iff.mp hν)
  rw [Finsupp.degree_eq_weight_one]
  exact this.ge

theorem homogeneousComponent_eq_zero_of_mem_degFil {e e' : ℕ} {x : MvPolynomial σ k}
    (hx : x ∈ degFil e) (he : e' < e) : homogeneousComponent e' x = 0 := by
  classical
  ext ν
  rw [coeff_homogeneousComponent, show (0 : MvPolynomial σ k).coeff ν = 0 by simp]
  split_ifs with h
  · by_contra hc
    have := hx ν (mem_support_iff.mpr hc)
    omega
  · rfl

/-- The truncation ideal is homogeneous. -/
theorem homogeneousComponent_mem_truncIdeal {t : σ → ℕ} {x : MvPolynomial σ k}
    (hx : x ∈ truncIdeal t) (e : ℕ) : homogeneousComponent e x ∈ truncIdeal t := by
  classical
  rw [truncIdeal, mem_ideal_span_monomial_image] at hx ⊢
  intro ν hν
  apply hx ν
  rw [mem_support_iff, coeff_homogeneousComponent] at hν
  rw [mem_support_iff]
  split_ifs at hν
  · exact hν
  · exact absurd rfl hν

/-- The filtration of the truncated polynomial ring by total degree. -/
def fil (t : σ → ℕ) (e : ℕ) : Ideal (MvPolynomial σ k) :=
  degFil e ⊔ truncIdeal t

theorem fil_mul_le (t : σ → ℕ) (a b : ℕ) :
    fil (k := k) t a * fil t b ≤ fil t (a + b) := by
  unfold fil
  rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  refine sup_le (sup_le (le_sup_of_le_left (degFil_mul_le a b)) ?_) (sup_le ?_ ?_)
  · exact le_sup_of_le_right Ideal.mul_le_right
  · exact le_sup_of_le_right Ideal.mul_le_left
  · exact le_sup_of_le_right Ideal.mul_le_left

theorem fil_antitone (t : σ → ℕ) {a b : ℕ} (h : a ≤ b) :
    fil (k := k) t b ≤ fil t a :=
  sup_le_sup_right (degFil_antitone h) _

theorem mul_mem_fil {t : σ → ℕ} {a b : ℕ} {x y : MvPolynomial σ k}
    (hx : x ∈ fil t a) (hy : y ∈ fil t b) : x * y ∈ fil t (a + b) :=
  fil_mul_le t a b (Ideal.mul_mem_mul hx hy)

theorem pow_mem_fil {t : σ → ℕ} {a : ℕ} {x : MvPolynomial σ k}
    (hx : x ∈ fil t a) (m : ℕ) : x ^ m ∈ fil t (a * m) := by
  induction m with
  | zero => simp [fil, degFil_zero]
  | succ m ih => rw [pow_succ, Nat.mul_succ]; exact mul_mem_fil ih hx

theorem truncIdeal_le_fil (t : σ → ℕ) (e : ℕ) : truncIdeal t ≤ fil (k := k) t e :=
  le_sup_right

theorem degFil_le_fil (t : σ → ℕ) (e : ℕ) : degFil e ≤ fil (k := k) t e :=
  le_sup_left

theorem fil_zero (t : σ → ℕ) : fil (k := k) t 0 = ⊤ := by
  simp [fil, degFil_zero]

/-- Below the degree `e`, an element of `fil t e` has its homogeneous components in the
truncation ideal. -/
theorem homogeneousComponent_mem_of_mem_fil {t : σ → ℕ} {e e' : ℕ} {x : MvPolynomial σ k}
    (hx : x ∈ fil t e) (he : e' < e) : homogeneousComponent e' x ∈ truncIdeal t := by
  obtain ⟨d, hd, i, hi, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, homogeneousComponent_eq_zero_of_mem_degFil hd he, zero_add]
  exact homogeneousComponent_mem_truncIdeal hi e'

/-- **Least degree in a relation** (`layer.tex` l.191–193). Suppose the classes of the
homogeneous `u i` of degree `e i` are linearly independent modulo the truncation ideal, and
`O i ≡ u i` modulo degrees above `e i` and truncation. Then the classes of the `O i` are
linearly independent. -/
theorem linearIndependent_of_leading {ι : Type*} (t : σ → ℕ) (O u : ι → MvPolynomial σ k)
    (e : ι → ℕ) (hu : ∀ i, (u i).IsHomogeneous (e i))
    (hO : ∀ i, O i - u i ∈ fil t (e i + 1))
    (hli : LinearIndependent k fun i => Ideal.Quotient.mk (truncIdeal t) (u i)) :
    LinearIndependent k fun i => Ideal.Quotient.mk (truncIdeal t) (O i) := by
  classical
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hg
  by_contra hne
  push Not at hne
  let s' := s.filter fun i => g i ≠ 0
  have hs' : s'.Nonempty := by
    obtain ⟨i, hi, hgi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ := s'.exists_min_image e hs'
  set e₀ := e i₀
  have hsum : ∑ i ∈ s, g i • O i ∈ truncIdeal t := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, map_sum]
    simpa only [map_smul, Ideal.Quotient.mkₐ_eq_mk] using hg
  have hcomp := homogeneousComponent_mem_truncIdeal hsum e₀
  rw [map_sum] at hcomp
  simp only [map_smul] at hcomp
  have hterm : ∀ i ∈ s, g i • homogeneousComponent e₀ (O i) -
      (if e₀ = e i then g i • u i else 0) ∈ truncIdeal t := by
    intro i hi
    by_cases hgi : g i = 0
    · simp [hgi]
    have hle : e₀ ≤ e i := hmin i (Finset.mem_filter.mpr ⟨hi, hgi⟩)
    have h1 : homogeneousComponent e₀ (O i - u i) ∈ truncIdeal t :=
      homogeneousComponent_mem_of_mem_fil (hO i) (by omega)
    have h2 : homogeneousComponent e₀ (u i) = if e₀ = e i then u i else 0 :=
      homogeneousComponent_of_mem (hu i)
    rw [map_sub, h2] at h1
    have := Ideal.mul_mem_left _ (C (g i)) h1
    split_ifs at this ⊢ with h
    · simpa [smul_eq_C_mul, mul_sub] using this
    · simpa [smul_eq_C_mul] using this
  have hrel : ∑ i ∈ s.filter (fun i => e₀ = e i), g i • u i ∈ truncIdeal t := by
    have := Ideal.sub_mem _ hcomp (Ideal.sum_mem _ hterm)
    rwa [Finset.sum_sub_distrib, sub_sub_cancel, ← Finset.sum_filter] at this
  have hz : ∑ i ∈ s.filter (fun i => e₀ = e i),
      g i • Ideal.Quotient.mk (truncIdeal t) (u i) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, map_sum] at hrel
    simpa only [map_smul, Ideal.Quotient.mkₐ_eq_mk] using hrel
  have := hli _ g hz i₀ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi₀).1, rfl⟩)
  exact (Finset.mem_filter.mp hi₀).2 this

end Filtration

section Dickson

variable {R : Type*} [CommRing R] {σ : Type*}

/-- The coefficients of `∏ (t + a_i)` with `a_i` linear forms are homogeneous. -/
theorem isHomogeneous_coeff_prod {ι : Type*} (s : Finset ι) (a : ι → MvPolynomial σ R)
    (ha : ∀ i ∈ s, (a i).IsHomogeneous 1) (m : ℕ) :
    ((∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff m).IsHomogeneous (s.card - m) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rcases m with _ | m
    · simpa using isHomogeneous_one σ R
    · simp [Polynomial.coeff_one, isHomogeneous_zero]
  | insert j s hj ih =>
    have ha' : ∀ i ∈ s, (a i).IsHomogeneous 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hdeg : (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).natDegree ≤ s.card := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_X_le) (by simp)).trans ?_
      simp
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, add_mul]
    set F := ∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))
    have hj1 := ha j (Finset.mem_insert_self j s)
    rcases m with _ | m
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, zero_add, Polynomial.coeff_C_mul]
      have := hj1.mul (ih ha' 0)
      convert this using 1
      omega
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      refine IsHomogeneous.add ?_ ?_
      · convert ih ha' m using 1
        omega
      · by_cases hm : m + 1 ≤ s.card
        · convert hj1.mul (ih ha' (m + 1)) using 1
          omega
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
          exact isHomogeneous_zero _ _ _

variable {p : ℕ} [Fact p.Prime] [Fintype σ] [DecidableEq σ]

/-- The linear substitution `X_i ↦ ∑_l A_{l i} X_l`. -/
def linSubst (A : Matrix σ σ (ZMod p)) :
    MvPolynomial σ (ZMod p) →ₐ[ZMod p] MvPolynomial σ (ZMod p) :=
  aeval fun i => ∑ l, A l i • X l

/-- Invariance under all linear substitutions by `GL_d(𝔽_p)`. -/
def IsLinInvariant (Q : MvPolynomial σ (ZMod p)) : Prop :=
  ∀ A : (Matrix σ σ (ZMod p))ˣ, linSubst A.val Q = Q

/-- The linear form `v · X`. -/
def linForm (v : σ → ZMod p) : MvPolynomial σ (ZMod p) :=
  ∑ i, v i • X i

omit [DecidableEq σ] in
theorem linSubst_linForm (A : Matrix σ σ (ZMod p)) (v : σ → ZMod p) :
    linSubst A (linForm v) = linForm (A.mulVec v) := by
  simp only [linForm, map_sum, map_smul, linSubst, aeval_X, Finset.smul_sum, smul_smul,
    Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

omit [DecidableEq σ] in
theorem isHomogeneous_linForm (v : σ → ZMod p) : (linForm v).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  simpa using (isHomogeneous_X (ZMod p) i).C_mul (v i)

/-- The polynomial `∏_{v ∈ 𝔽_p^d} (t + v · X)` of `layer.tex` l.160–163. -/
def dickson : Polynomial (MvPolynomial σ (ZMod p)) :=
  ∏ v : σ → ZMod p, (Polynomial.X + Polynomial.C (linForm v))

theorem monic_dickson : (dickson (σ := σ) (p := p)).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _

theorem natDegree_dickson :
    (dickson (σ := σ) (p := p)).natDegree = Fintype.card (σ → ZMod p) := by
  rw [dickson, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
  simp

theorem isHomogeneous_coeff_dickson (m : ℕ) :
    ((dickson (σ := σ) (p := p)).coeff m).IsHomogeneous (Fintype.card (σ → ZMod p) - m) :=
  isHomogeneous_coeff_prod _ _ (fun v _ => isHomogeneous_linForm v) m

theorem isLinInvariant_coeff_dickson (m : ℕ) :
    IsLinInvariant ((dickson (σ := σ) (p := p)).coeff m) := by
  intro A
  have hbij : Function.Bijective fun v : σ → ZMod p => A.val.mulVec v := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun v => A⁻¹.val.mulVec v, fun v => ?_, fun v => ?_⟩
    · simp [Matrix.mulVec_mulVec]
    · simp [Matrix.mulVec_mulVec]
  have hmap : (dickson (σ := σ) (p := p)).map (linSubst A.val).toRingHom = dickson := by
    rw [dickson, Polynomial.map_prod]
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, linSubst_linForm]
    exact Fintype.prod_bijective _ hbij _ _ fun _ => rfl
  have := congrArg (fun F => Polynomial.coeff F m) hmap
  simpa [Polynomial.coeff_map] using this

/-- Each variable is a root of `dickson`. -/
theorem eval_X_dickson (i : σ) : (dickson (σ := σ) (p := p)).eval (X i) = 0 := by
  rw [dickson, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (-Pi.single i 1)) ?_
  simp [linForm, Pi.single_apply]

/-- The monic relation of `X_i` over the invariants. -/
theorem X_pow_card_eq (i : σ) :
    X i ^ Fintype.card (σ → ZMod p) =
      -∑ e ∈ Finset.range (Fintype.card (σ → ZMod p)),
        (dickson (σ := σ) (p := p)).coeff e * X i ^ e := by
  have h := eval_X_dickson (σ := σ) (p := p) i
  rw [Polynomial.eval_eq_sum_range, natDegree_dickson, Finset.sum_range_succ,
    ← natDegree_dickson (σ := σ) (p := p), monic_dickson.coeff_natDegree, one_mul,
    natDegree_dickson] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

/-- The homogeneous invariants of `GL_d(𝔽_p)`. -/
def homInv : Set (MvPolynomial σ (ZMod p)) :=
  {Q | (∃ r, Q.IsHomogeneous r) ∧ IsLinInvariant Q}

theorem mul_mem_homInv {Q Q' : MvPolynomial σ (ZMod p)} (hQ : Q ∈ homInv) (hQ' : Q' ∈ homInv) :
    Q * Q' ∈ homInv := by
  obtain ⟨⟨r, hr⟩, hi⟩ := hQ
  obtain ⟨⟨r', hr'⟩, hi'⟩ := hQ'
  exact ⟨⟨r + r', hr.mul hr'⟩, fun A => by rw [map_mul, hi A, hi' A]⟩

theorem one_mem_homInv : (1 : MvPolynomial σ (ZMod p)) ∈ homInv :=
  ⟨⟨0, isHomogeneous_one _ _⟩, fun _ => map_one _⟩

/-- The products `Q^{p^l} X^μ` with `Q` a homogeneous invariant and all exponents of `μ`
below `p^{d+l}`. -/
def invGens (l : ℕ) : Set (MvPolynomial σ (ZMod p)) :=
  {y | ∃ Q ∈ homInv, ∃ μ : σ →₀ ℕ,
    (∀ i, μ i < Fintype.card (σ → ZMod p) * p ^ l) ∧ y = Q ^ p ^ l * monomial μ 1}

theorem mul_mem_span_invGens {l : ℕ} {c : MvPolynomial σ (ZMod p)} (hc : c ∈ homInv)
    {y : MvPolynomial σ (ZMod p)} (hy : y ∈ Submodule.span (ZMod p) (invGens l)) :
    c ^ p ^ l * y ∈ Submodule.span (ZMod p) (invGens l) := by
  have : Submodule.span (ZMod p) (invGens (p := p) (σ := σ) l) ≤
      (Submodule.span (ZMod p) (invGens l)).comap (LinearMap.mulLeft (ZMod p) (c ^ p ^ l)) := by
    rw [Submodule.span_le]
    rintro _ ⟨Q, hQ, μ, hμ, rfl⟩
    refine Submodule.subset_span ⟨c * Q, mul_mem_homInv hc hQ, μ, hμ, ?_⟩
    simp only [LinearMap.mulLeft_apply, mul_pow, mul_assoc]
  exact this hy

/-- **Module generators over the invariants** (`layer.tex` l.153–166): `𝔽_p[X]` is spanned
over `𝔽_p` by the products `Q^{p^l} X^μ` with `Q` a homogeneous invariant of `GL_d(𝔽_p)` and
all exponents of `μ` below `p^{d+l}`. -/
theorem monomial_mem_span_invGens (l : ℕ) (ν : σ →₀ ℕ) :
    monomial ν (1 : ZMod p) ∈ Submodule.span (ZMod p) (invGens l) := by
  classical
  set N := Fintype.card (σ → ZMod p)
  induction h : ν.degree using Nat.strong_induction_on generalizing ν with
  | _ D ih =>
  by_cases hν : ∀ i, ν i < N * p ^ l
  · exact Submodule.subset_span ⟨1, one_mem_homInv, ν, hν, by simp⟩
  push Not at hν
  obtain ⟨i, hi⟩ := hν
  set ν' := ν - Finsupp.single i (N * p ^ l)
  have hνeq : ν = ν' + Finsupp.single i (N * p ^ l) := by
    ext j
    simp only [ν', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    split_ifs with hj
    · subst hj; omega
    · omega
  have hX : X i ^ (N * p ^ l) = -∑ e ∈ Finset.range N,
      ((dickson (σ := σ) (p := p)).coeff e) ^ p ^ l * X i ^ (e * p ^ l) := by
    rw [pow_mul, X_pow_card_eq, ← iterateFrobenius_def (p := p), map_neg, map_sum]
    simp only [map_mul, iterateFrobenius_def, ← pow_mul]
    rfl
  have hmon : monomial ν (1 : ZMod p) = -∑ e ∈ Finset.range N,
      ((dickson (σ := σ) (p := p)).coeff e) ^ p ^ l *
        monomial (ν' + Finsupp.single i (e * p ^ l)) 1 := by
    have hm (c : ℕ) : monomial (ν' + Finsupp.single i c) (1 : ZMod p) =
        monomial ν' 1 * X i ^ c := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    rw [hνeq, hm, hX, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hm]
    ring
  rw [hmon]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun e he => ?_)
  refine mul_mem_span_invGens ⟨⟨_, isHomogeneous_coeff_dickson e⟩,
    isLinInvariant_coeff_dickson e⟩ (ih _ ?_ _ rfl)
  rw [Finset.mem_range] at he
  have hlt : e * p ^ l < N * p ^ l :=
    Nat.mul_lt_mul_of_pos_right he (pow_pos (Fact.out : p.Prime).pos l)
  rw [← h, hνeq, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]
  omega

theorem mem_span_invGens (l : ℕ) (y : MvPolynomial σ (ZMod p)) :
    y ∈ Submodule.span (ZMod p) (invGens l) := by
  rw [y.as_sum]
  refine Submodule.sum_mem _ fun ν _ => ?_
  rw [← mul_one (y.coeff ν), ← smul_eq_mul, ← smul_monomial]
  exact Submodule.smul_mem _ _ (monomial_mem_span_invGens l ν)

end Dickson

section Counting

variable {p : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The span `\overline{P B^{p^l}}` of the classes of `P Q^{p^l}` with `Q` a homogeneous
invariant (`layer.tex` l.168). -/
def leadingInvImage (t : σ → ℕ) (l : ℕ) (P : MvPolynomial σ (ZMod p)) :
    Submodule (ZMod p) (MvPolynomial σ (ZMod p) ⧸ truncIdeal t) :=
  Submodule.span (ZMod p) ((fun Q => Ideal.Quotient.mk (truncIdeal t) (P * Q ^ p ^ l)) '' homInv)

/-- **The first inequality of `layer.tex` l.168–173**: `\overline{P R}` is the sum of the
images of `\overline{P B^{p^l}}` under multiplication by the `p^{d(d+l)}` module generators. -/
theorem finrank_leading_le (t : σ → ℕ) (l : ℕ) (P : MvPolynomial σ (ZMod p)) :
    Module.finrank (ZMod p)
        ((Ideal.map (Ideal.Quotient.mk (truncIdeal t)) (Ideal.span {P})).restrictScalars
          (ZMod p)) ≤
      (Fintype.card (σ → ZMod p) * p ^ l) ^ Fintype.card σ *
        Module.finrank (ZMod p) (leadingInvImage t l P) := by
  classical
  have := finite_quotient_truncIdeal (k := ZMod p) t
  set N' := Fintype.card (σ → ZMod p) * p ^ l
  set S := leadingInvImage t l P
  let mk := Ideal.Quotient.mkₐ (ZMod p) (truncIdeal (k := ZMod p) t)
  let mon : (σ → Fin N') → MvPolynomial σ (ZMod p) := fun μ =>
    monomial (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) 1
  let Ψ : ((σ → Fin N') → S) →ₗ[ZMod p] (MvPolynomial σ (ZMod p) ⧸ truncIdeal t) :=
    ∑ μ, (LinearMap.mulLeft (ZMod p) (mk (mon μ))) ∘ₗ S.subtype ∘ₗ LinearMap.proj μ
  have hΨ (μ : σ → Fin N') (z : S) : Ψ (Pi.single μ z) = mk (mon μ) * z := by
    rw [LinearMap.sum_apply, Finset.sum_eq_single μ]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ μ) h
  have hgen (y : MvPolynomial σ (ZMod p)) : mk (y * P) ∈ LinearMap.range Ψ := by
    induction mem_span_invGens (p := p) l y using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨Q, hQ, μ, hμ, rfl⟩ := hx
      let μ' : σ → Fin N' := fun i => ⟨μ i, hμ i⟩
      have hmon : mon μ' = monomial μ 1 := by
        simp only [mon]
        congr 1
        ext i
        simp [μ']
      have hS : mk (P * Q ^ p ^ l) ∈ S := Submodule.subset_span ⟨Q, hQ, rfl⟩
      refine ⟨Pi.single μ' ⟨_, hS⟩, ?_⟩
      rw [hΨ, hmon, Submodule.coe_mk, ← map_mul]
      congr 1
      ring
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc, map_smul]; exact Submodule.smul_mem _ c hx
  have hle : (Ideal.map (Ideal.Quotient.mk (truncIdeal t)) (Ideal.span {P})).restrictScalars
      (ZMod p) ≤ LinearMap.range Ψ := by
    intro z hz
    rw [Submodule.restrictScalars_mem,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    exact hgen y
  calc _ ≤ Module.finrank (ZMod p) (LinearMap.range Ψ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank (ZMod p) ((σ → Fin N') → S) := LinearMap.finrank_range_le Ψ
    _ = _ := by
      rw [Module.finrank_pi_fintype]
      simp [Finset.sum_const]

end Counting

section Approximation

variable {k σ : Type*} [Field k] {t : σ → ℕ}

theorem X_mem_fil (i : σ) : (X i : MvPolynomial σ k) ∈ fil t 1 :=
  degFil_le_fil t 1 (mem_degFil_of_isHomogeneous (isHomogeneous_X k i))

theorem mem_fil_of_mem_degFil {e : ℕ} {x : MvPolynomial σ k} (hx : x ∈ degFil e) :
    x ∈ fil t e :=
  degFil_le_fil t e hx

/-- A polynomial without homogeneous components of degree at most `s` lies in degrees above
`s`. -/
theorem mem_degFil_of_homogeneousComponent {s : ℕ} {x : MvPolynomial σ k}
    (h : ∀ e ≤ s, homogeneousComponent e x = 0) : x ∈ degFil (s + 1) := by
  intro ν hν
  by_contra hlt
  have := congrArg (fun y => y.coeff ν) (h ν.degree (by omega))
  simp only [coeff_homogeneousComponent] at this
  exact (mem_support_iff.mp hν) (by simpa using this)

theorem one_add_pow_sub_mem_fil {d : ℕ} {y : MvPolynomial σ k} (hy : y ∈ fil t d) (w : ℕ) :
    (1 + y) ^ w - 1 - (w : MvPolynomial σ k) * y ∈ fil t (2 * d) := by
  induction w with
  | zero => simp
  | succ w ih =>
    have h2 : y * y ∈ fil t (2 * d) := by rw [two_mul]; exact mul_mem_fil hy hy
    have : (1 + y) ^ (w + 1) - 1 - ((w + 1 : ℕ) : MvPolynomial σ k) * y =
        (1 + y) * ((1 + y) ^ w - 1 - (w : MvPolynomial σ k) * y) +
          (w : MvPolynomial σ k) * (y * y) := by
      push_cast; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_left _ _ h2)

/-- A product of elements `1 + b_j` up to degree `2d` is `1 + ∑ b_j` up to degree `2d`. -/
theorem prod_sub_one_sub_sum_mem_fil {ι : Type*} (s : Finset ι) {d : ℕ}
    (a b : ι → MvPolynomial σ k) (hab : ∀ j ∈ s, a j - 1 - b j ∈ fil t (2 * d))
    (hb : ∀ j ∈ s, b j ∈ fil t d) :
    ∏ j ∈ s, a j - 1 - ∑ j ∈ s, b j ∈ fil t (2 * d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hE := hab j (Finset.mem_insert_self j s)
    have hbj := hb j (Finset.mem_insert_self j s)
    have hEs := ih (fun i hi => hab i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have hbs : ∑ i ∈ s, b i ∈ fil t d :=
      Ideal.sum_mem _ fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have : a j * ∏ i ∈ s, a i - 1 - (b j + ∑ i ∈ s, b i) =
        (a j - 1 - b j) * ∏ i ∈ s, a i + (∏ i ∈ s, a i - 1 - ∑ i ∈ s, b i) +
          b j * (∏ i ∈ s, a i - 1 - ∑ i ∈ s, b i) + b j * ∑ i ∈ s, b i := by ring
    rw [this]
    refine add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ hE) hEs)
      (Ideal.mul_mem_left _ _ hEs)) ?_
    rw [two_mul]
    exact mul_mem_fil hbj hbs

theorem pow_sub_pow_mem_fil {a b : MvPolynomial σ k} (hab : a - b ∈ fil t 2)
    (hb : b ∈ fil t 1) (m : ℕ) : a ^ m - b ^ m ∈ fil t (m + 1) := by
  rcases m with _ | m
  · simp
  have ha : a ∈ fil t 1 := by
    have := add_mem (fil_antitone t (by norm_num) hab) hb
    rwa [sub_add_cancel] at this
  rw [← Commute.geom_sum₂_mul (Commute.all a b)]
  have hsum : ∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m + 1 - 1 - i) ∈ fil t m := by
    refine Ideal.sum_mem _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    have := mul_mem_fil (pow_mem_fil ha i) (pow_mem_fil hb (m + 1 - 1 - i))
    refine fil_antitone t ?_ this
    omega
  have := mul_mem_fil hsum hab
  exact fil_antitone t (by omega) this

/-- Products of powers of approximations. -/
theorem prod_pow_sub_prod_pow_mem_fil {ι : Type*} (s : Finset ι) (a b : ι → MvPolynomial σ k)
    (hab : ∀ i ∈ s, a i - b i ∈ fil t 2) (hb : ∀ i ∈ s, b i ∈ fil t 1) (ν : ι → ℕ) :
    ∏ i ∈ s, a i ^ ν i - ∏ i ∈ s, b i ^ ν i ∈ fil t (∑ i ∈ s, ν i + 1) ∧
      ∏ i ∈ s, b i ^ ν i ∈ fil t (∑ i ∈ s, ν i) ∧
      ∏ i ∈ s, a i ^ ν i ∈ fil t (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fil_zero]
  | insert j s hj ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun i hi => hab i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have hbj := hb j (Finset.mem_insert_self j s)
    have hj' := hab j (Finset.mem_insert_self j s)
    have haj : a j ∈ fil t 1 := by
      have := add_mem (fil_antitone t (by norm_num) hj') hbj
      rwa [sub_add_cancel] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    refine ⟨?_, ?_, ?_⟩
    · have e : a j ^ ν j * ∏ i ∈ s, a i ^ ν i - b j ^ ν j * ∏ i ∈ s, b i ^ ν i =
          (a j ^ ν j - b j ^ ν j) * ∏ i ∈ s, a i ^ ν i +
            b j ^ ν j * (∏ i ∈ s, a i ^ ν i - ∏ i ∈ s, b i ^ ν i) := by ring
      rw [e]
      refine add_mem ?_ ?_
      · have := mul_mem_fil (pow_sub_pow_mem_fil hj' hbj (ν j)) h3
        exact fil_antitone t (by omega) this
      · have := mul_mem_fil (pow_mem_fil hbj (ν j)) h1
        exact fil_antitone t (by omega) this
    · have := mul_mem_fil (pow_mem_fil hbj (ν j)) h2
      exact fil_antitone t (by omega) this
    · have := mul_mem_fil (pow_mem_fil haj (ν j)) h3
      exact fil_antitone t (by omega) this

/-- **Substituting approximations into a form** (`layer.tex` l.180–184). If `a_i ≡ b_i`
up to degree `2` with `b_i` of degree at least `1`, then `Q(a) ≡ Q(b)` up to degree `r + 1`
for `Q` homogeneous of degree `r`; moreover `Q(b)` has degree at least `r`. -/
theorem aeval_sub_aeval_mem_fil [Fintype σ] {τ : Type*} [Fintype τ] {t : τ → ℕ}
    (a b : σ → MvPolynomial τ k)
    (hab : ∀ i, a i - b i ∈ fil t 2) (hb : ∀ i, b i ∈ fil t 1) {Q : MvPolynomial σ k} {r : ℕ}
    (hQ : Q.IsHomogeneous r) :
    aeval a Q - aeval b Q ∈ fil t (r + 1) ∧ aeval b Q ∈ fil t r ∧ aeval a Q ∈ fil t r := by
  classical
  simp only [aeval_def, eval₂_eq']
  have hdeg : ∀ ν ∈ Q.support, ∑ i, ν i = r := by
    intro ν hν
    have := hQ (mem_support_iff.mp hν)
    rw [Finsupp.weight_apply] at this
    simpa [Finsupp.sum_fintype] using this
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun ν hν => ?_
    rw [← mul_sub]
    refine Ideal.mul_mem_left _ _ ?_
    have := (prod_pow_sub_prod_pow_mem_fil Finset.univ a b (fun i _ => hab i)
      (fun i _ => hb i) ν).1
    rwa [hdeg ν hν] at this
  · refine Ideal.sum_mem _ fun ν hν => Ideal.mul_mem_left _ _ ?_
    have := (prod_pow_sub_prod_pow_mem_fil Finset.univ a b (fun i _ => hab i)
      (fun i _ => hb i) ν).2.1
    rwa [hdeg ν hν] at this
  · refine Ideal.sum_mem _ fun ν hν => Ideal.mul_mem_left _ _ ?_
    have := (prod_pow_sub_prod_pow_mem_fil Finset.univ a b (fun i _ => hab i)
      (fun i _ => hb i) ν).2.2
    rwa [hdeg ν hν] at this

end Approximation

section Witness

/-! ### Detecting a weighted measure (`layer.tex` l.80–107)

Point masses are the products `∏ (1 + X_i)^{a_i}`. We show that these are independent, bound
their exponents, and compare the substitution `X_u ↦ X^{P^u}` with a lexicographic order. -/

variable {K σ : Type*} [Field K]

/-- The exponents of `∏ (1 + X_i)^{a_i}` are bounded by `a`. -/
theorem le_of_mem_support_prod_one_add_X_pow [Fintype σ] {a : σ → ℕ} {ν : σ →₀ ℕ}
    (hν : ν ∈ (∏ i, (1 + X i : MvPolynomial σ K) ^ a i).support) (i : σ) : ν i ≤ a i := by
  classical
  refine (monomial_le_degreeOf i hν).trans ((degreeOf_prod_le _ _ _).trans ?_)
  calc ∑ l, degreeOf i ((1 + X l : MvPolynomial σ K) ^ a l)
      ≤ ∑ l, a l * (if i = l then 1 else 0) := Finset.sum_le_sum fun l _ => by
        refine (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)
        refine (degreeOf_add_le _ _ _).trans ?_
        rw [degreeOf_one, degreeOf_X, Nat.zero_max]
    _ = a i := by simp

/-- **Point masses are independent** (`layer.tex` l.54–58): the products `∏ (1 + X_i)^{a_i}`
have distinct leading monomials `X^a`. -/
theorem linearIndependent_prod_one_add_X_pow [Fintype σ] :
    LinearIndependent K fun a : σ → ℕ => ∏ i, (1 + X i : MvPolynomial σ K) ^ a i := by
  classical
  let e := Fintype.equivFin σ
  let _ : LinearOrder σ := LinearOrder.lift' e e.injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  let m : MonomialOrder σ := MonomialOrder.lex
  have hX (i : σ) : (1 + X i : MvPolynomial σ K) ≠ 0 := by
    intro h
    have := congrArg (fun x : MvPolynomial σ K => x.coeff 0) h
    simp [coeff_X] at this
  have hne (a : σ → ℕ) : (∏ i, (1 + X i : MvPolynomial σ K) ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hX i)
  have hdeg (a : σ → ℕ) : m.degree (∏ i, (1 + X i : MvPolynomial σ K) ^ a i) =
      ∑ i, a i • Finsupp.single i 1 := by
    rw [m.degree_prod fun i _ => pow_ne_zero _ (hX i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [m.degree_pow, add_comm, m.degree_add_of_lt, m.degree_X]
    rw [m.degree_one, m.degree_X, map_zero, MonomialOrder.toSyn_lt_iff_ne_zero, ne_eq,
      m.toSyn_eq_zero_iff]
    exact Finsupp.single_ne_zero.mpr one_ne_zero
  have hinj : Function.Injective fun a : σ → ℕ => ∑ i, a i • Finsupp.single i 1 := by
    intro a b h
    funext i
    have := congrArg (fun x : σ →₀ ℕ => x i) h
    simpa [Finsupp.finsetSum_apply, Finsupp.single_apply] using this
  rw [linearIndependent_iff']
  intro s g hs i hi
  by_contra hgi
  set s' := s.filter fun a => g a ≠ 0
  have hs' : s'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨b, hb, hmax⟩ := s'.exists_max_image
    (fun a => m.toSyn (m.degree (∏ i, (1 + X i : MvPolynomial σ K) ^ a i))) hs'
  have key := congrArg
    (fun x : MvPolynomial σ K => x.coeff (m.degree (∏ i, (1 + X i : MvPolynomial σ K) ^ b i))) hs
  rw [coeff_sum, Finset.sum_eq_single b] at key
  · rw [coeff_smul, smul_eq_mul] at key
    exact mul_ne_zero (Finset.mem_filter.mp hb).2 (m.coeff_degree_ne_zero_iff.mpr (hne b))
      (key.trans (by simp))
  · intro a ha hab
    rw [coeff_smul]
    by_cases hga : g a = 0
    · rw [hga, zero_smul]
    · rw [m.coeff_eq_zero_of_lt, smul_zero]
      refine lt_of_le_of_ne (hmax a (Finset.mem_filter.mpr ⟨ha, hga⟩)) fun h => hab ?_
      exact hinj ((hdeg a).symm.trans ((m.toSyn.injective h).trans (hdeg b)))
  · intro hb'
    exact absurd (Finset.mem_filter.mp hb).1 hb'

/-- The generators `X_i^{t_i}` of the truncation ideal. -/
theorem X_pow_self_mem_truncIdeal (t : σ → ℕ) (i : σ) :
    (X i : MvPolynomial σ K) ^ t i ∈ truncIdeal t :=
  Ideal.subset_span ⟨_, ⟨i, rfl⟩, by simp [X_pow_eq_monomial]⟩

/-- Coefficients below the truncation orders vanish on the truncation ideal. -/
theorem coeff_eq_zero_of_mem_truncIdeal {t : σ → ℕ} {x : MvPolynomial σ K}
    (hx : x ∈ truncIdeal t) {ν : σ →₀ ℕ} (hν : ∀ i, ν i < t i) : x.coeff ν = 0 := by
  classical
  rw [truncIdeal, mem_ideal_span_monomial_image] at hx
  by_contra h
  obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hx ν (mem_support_iff.mpr h)
  have := Finsupp.le_def.mp hle i
  simp only [Finsupp.single_eq_same] at this
  exact absurd (hν i) (not_lt.mpr this)

/-- Coefficients below the truncation orders only depend on the class modulo truncation. -/
theorem coeff_eq_of_sub_mem_truncIdeal {t : σ → ℕ} {x y : MvPolynomial σ K}
    (h : x - y ∈ truncIdeal t) {ν : σ →₀ ℕ} (hν : ∀ i, ν i < t i) : x.coeff ν = y.coeff ν := by
  rw [← sub_eq_zero, ← coeff_sub]
  exact coeff_eq_zero_of_mem_truncIdeal h hν

/-- The substitution `X_i ↦ X^{(p^m)^{g_i}}` on a point mass in characteristic `p`. -/
theorem aeval_prod_one_add_X_pow {p : ℕ} [Fact p.Prime] [Fintype σ] (m : ℕ) (g a : σ → ℕ) :
    aeval (fun i => (X () : MvPolynomial Unit (ZMod p)) ^ (p ^ m) ^ g i)
        (∏ i, (1 + X i : MvPolynomial σ (ZMod p)) ^ a i) =
      (1 + X ()) ^ ∑ i, (p ^ m) ^ g i * a i := by
  rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : (1 + X () : MvPolynomial Unit (ZMod p)) ^ (p ^ m) ^ g i =
      1 + X () ^ (p ^ m) ^ g i := by
    rw [← pow_mul, add_pow_char_pow, one_pow]
  rw [map_pow, map_add, map_one, aeval_X, ← h, ← pow_mul]

/-- The coefficients of the substitution `X_w ↦ X^{P^w}`. -/
theorem coeff_aeval_X_pow_pow (P : ℕ) (T : MvPolynomial ℕ K) (E : ℕ) :
    (aeval (fun w => (X () : MvPolynomial Unit K) ^ P ^ w) T).coeff (Finsupp.single () E) =
      ∑ ν ∈ T.support, if (ν.sum fun w e => P ^ w * e) = E then T.coeff ν else 0 := by
  classical
  conv_lhs => rw [T.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod]
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, coeff_X_pow, Finsupp.sum]
  simp only [(Finsupp.single_injective ()).eq_iff, mul_ite, mul_one, mul_zero]

/-- A sum of digits below `P` stays below the next power. -/
theorem sum_range_pow_mul_lt {P : ℕ} {g : ℕ → ℕ} (hg : ∀ w, g w < P) (i : ℕ) :
    ∑ w ∈ range i, P ^ w * g w < P ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, pow_succ]
    have h := Nat.mul_le_mul_left (P ^ i) (hg i)
    rw [Nat.mul_succ] at h
    linarith

/-- **The least vector cannot cancel** (`layer.tex` l.100–106): at the first differing position
from the top, an increase of one costs more than all lower digits. -/
theorem sum_pow_mul_lt_of_colex {K P : ℕ} {ν μ : ℕ →₀ ℕ} (hν : ∀ w ∈ ν.support, w < K)
    (hμK : ∀ w ∈ μ.support, w < K) (hμ : ∀ w, μ w < P)
    (h : toColex μ < toColex ν) :
    (μ.sum fun w e => P ^ w * e) < ν.sum fun w e => P ^ w * e := by
  obtain ⟨i, heq, hlt⟩ := Finsupp.Colex.lt_iff.mp h
  have hiK : i < K := hν i (Finsupp.mem_support_iff.mpr (by
    intro h0
    simp only [ofColex_toColex, h0] at hlt
    exact absurd hlt (Nat.not_lt_zero _)))
  simp only [ofColex_toColex] at heq hlt
  rw [Finsupp.sum_of_support_subset μ (s := range K) (fun w hw => mem_range.mpr (hμK w hw))
      _ (fun _ _ => mul_zero _),
    Finsupp.sum_of_support_subset ν (s := range K) (fun w hw => mem_range.mpr (hν w hw))
      _ (fun _ _ => mul_zero _),
    ← sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hiK),
    ← sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hiK)]
  have hIco : ∑ w ∈ Ico (i + 1) K, P ^ w * μ w = ∑ w ∈ Ico (i + 1) K, P ^ w * ν w :=
    sum_congr rfl fun w hw => by
      rw [heq w (by rw [mem_Ico] at hw; omega)]
  rw [hIco, sum_range_succ, sum_range_succ]
  have h1 := sum_range_pow_mul_lt hμ i
  have h2 : P ^ i * (μ i + 1) ≤ P ^ i * ν i := Nat.mul_le_mul_left _ hlt
  rw [Nat.mul_succ] at h2
  have h3 : 0 ≤ ∑ w ∈ range i, P ^ w * ν w := Nat.zero_le _
  linarith

end Witness

end SectionConjecture.PartI.SplitRank
