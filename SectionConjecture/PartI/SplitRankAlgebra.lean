import SectionConjecture.PartI.Invariants
import SectionConjecture.PartI.LeadingTerm
import SectionConjecture.PartI.LeastDegree
import SectionConjecture.PartI.SplitRank

/-!
# Algebra for draft Prop 4.4 (`prop:splitrank`)

The pure algebra in the proof of `prop:splitrank` (`layer.tex` l.117–194), over `𝔽_p` in
the truncated polynomial ring `𝔽_p[X] / (X_i ^ t_i)`.

* `degFil e`: the polynomials with all monomials of total degree at least `e`, and the
  filtration `fil t e = degFil e ⊔ truncIdeal t` of the truncated ring.
* `linearIndependent_of_leading`: "Their corresponding outputs are independent by considering
  the least degree in any relation" (`layer.tex` l.191–193).
* `homInv` and `leadingInvImage`: the homogeneous invariants of `GL_d(𝔽_p)` and the span
  `\overline{P B^{p^l}}` of `layer.tex` l.153–157.
* `finrank_leading_le`: the first inequality of `layer.tex` l.153–160. It follows from
  `finrank_image_le_glInvariantsPow` (`PartI/Invariants.lean`, the module generators of
  `layer.tex` l.138–151) and `image_glInvariantsPow_le_leadingInvImage`.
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
linearly independent. This is `SectionConjecture.linearIndependent_of_leading` for the image of
the filtration `fil t` in the truncated ring. -/
theorem linearIndependent_of_leading {ι : Type*} [Fintype ι] (t : σ → ℕ)
    (O u : ι → MvPolynomial σ k) (e : ι → ℕ) (hu : ∀ i, (u i).IsHomogeneous (e i))
    (hO : ∀ i, O i - u i ∈ fil t (e i + 1))
    (hli : LinearIndependent k fun i => Ideal.Quotient.mk (truncIdeal t) (u i)) :
    LinearIndependent k fun i => Ideal.Quotient.mk (truncIdeal t) (O i) := by
  classical
  let F : ℕ → Submodule k (MvPolynomial σ k ⧸ truncIdeal t) := fun e =>
    ((fil t e).restrictScalars k).map (Ideal.Quotient.mkₐ k (truncIdeal t)).toLinearMap
  have hmem {e : ℕ} {y : MvPolynomial σ k} :
      Ideal.Quotient.mk (truncIdeal t) y ∈ F e ↔ y ∈ fil t e := by
    constructor
    · rintro ⟨y', hy', hyy'⟩
      have h' : Ideal.Quotient.mk (truncIdeal t) y' = Ideal.Quotient.mk (truncIdeal t) y := hyy'
      have := add_mem (truncIdeal_le_fil t e (Ideal.Quotient.eq.mp h'.symm)) hy'
      rwa [sub_add_cancel] at this
    · exact fun hy => ⟨y, hy, rfl⟩
  have hsum (c : ι → k) (v : ι → MvPolynomial σ k) :
      ∑ i, c i • Ideal.Quotient.mk (truncIdeal t) (v i) =
        Ideal.Quotient.mk (truncIdeal t) (∑ i, c i • v i) := by
    rw [← Ideal.Quotient.mkₐ_eq_mk k, map_sum]
    simp only [map_smul]
  refine SectionConjecture.linearIndependent_of_leading F
    (fun a b hab => Submodule.map_mono fun x hx => fil_antitone t hab hx) _ e
    (fun i => hmem.mpr ?_) fun d c hc hd => ?_
  · have := add_mem (fil_antitone t (Nat.le_succ _) (hO i))
      (degFil_le_fil t _ (mem_degFil_of_isHomogeneous (hu i)))
    rwa [sub_add_cancel] at this
  rw [hsum] at hd
  have h1 := hmem.mp hd
  have h2 : ∑ i, c i • (O i - u i) ∈ fil t (d + 1) := Ideal.sum_mem _ fun i _ => by
    by_cases h : c i = 0
    · simp [h]
    · rw [smul_eq_C_mul, ← hc i h]
      exact Ideal.mul_mem_left _ _ (hO i)
  have h3 : ∑ i, c i • u i ∈ fil t (d + 1) := by
    have e3 : ∑ i, c i • u i = ∑ i, c i • O i - ∑ i, c i • (O i - u i) := by
      simp only [smul_sub, Finset.sum_sub_distrib, sub_sub_cancel]
    rw [e3]
    exact sub_mem h1 h2
  have hhom : (∑ i, c i • u i).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun i _ => by
    by_cases h : c i = 0
    · rw [h, zero_smul]
      exact isHomogeneous_zero _ _ _
    · rw [smul_eq_C_mul, ← hc i h]
      exact (hu i).C_mul _
  have h4 : Ideal.Quotient.mk (truncIdeal t) (∑ i, c i • u i) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, ← homogeneousComponent_eq_self hhom]
    exact homogeneousComponent_mem_of_mem_fil h3 (Nat.lt_succ_self d)
  rw [Fintype.linearIndependent_iff] at hli
  exact funext fun i => hli c (by rw [hsum, h4]) i

end Filtration

section Invariants

variable {p : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The homogeneous invariants of `GL_d(𝔽_p)`. -/
def homInv : Set (MvPolynomial σ (ZMod p)) :=
  {Q | (∃ r, Q.IsHomogeneous r) ∧ Q ∈ glInvariants p σ}

/-- A linear substitution preserves homogeneity. -/
theorem isHomogeneous_linSubst {Q : MvPolynomial σ (ZMod p)} {r : ℕ} (hQ : Q.IsHomogeneous r)
    (g : GL σ (ZMod p)) : (linSubst p σ g Q).IsHomogeneous r := by
  have hg (i : σ) : (∑ j, (g : Matrix σ σ (ZMod p)) i j • X j :
      MvPolynomial σ (ZMod p)).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => by
      rw [smul_eq_C_mul]
      exact (isHomogeneous_X (ZMod p) j).C_mul _
  simpa [linSubst] using hQ.aeval _ hg

/-- The homogeneous components of an invariant are invariant. -/
theorem homogeneousComponent_mem_glInvariants {Q : MvPolynomial σ (ZMod p)}
    (hQ : Q ∈ glInvariants p σ) (e : ℕ) : homogeneousComponent e Q ∈ glInvariants p σ := by
  classical
  rw [mem_glInvariants] at hQ ⊢
  intro g
  have h := congrArg (homogeneousComponent e) (hQ g)
  conv_lhs at h => rw [← sum_homogeneousComponent Q, map_sum, map_sum]
  refine Eq.trans ?_ h
  symm
  rw [Finset.sum_congr rfl fun i _ => homogeneousComponent_of_mem
    ((mem_homogeneousSubmodule _ _).mpr
      (isHomogeneous_linSubst (homogeneousComponent_isHomogeneous i Q) g)), Finset.sum_ite_eq]
  split_ifs with he
  · rfl
  · rw [Finset.mem_range] at he
    rw [homogeneousComponent_eq_zero (φ := Q) (n := e) (by omega), map_zero]

/-- The span `\overline{P B^{p^l}}` of the classes of `P Q^{p^l}` with `Q` a homogeneous
invariant (`layer.tex` l.153–157). -/
def leadingInvImage (t : σ → ℕ) (l : ℕ) (P : MvPolynomial σ (ZMod p)) :
    Submodule (ZMod p) (MvPolynomial σ (ZMod p) ⧸ truncIdeal t) :=
  Submodule.span (ZMod p) ((fun Q => Ideal.Quotient.mk (truncIdeal t) (P * Q ^ p ^ l)) '' homInv)

/-- The image of `P · B^{p^l}` lies in `leadingInvImage`: an invariant is the sum of its
homogeneous components, which are invariant, and `Q ↦ Q^{p^l}` is additive. -/
theorem image_glInvariantsPow_le_leadingInvImage (t : σ → ℕ) (l : ℕ)
    (P : MvPolynomial σ (ZMod p)) :
    ((Subalgebra.toSubmodule (glInvariantsPow p σ l)).map (LinearMap.mulLeft (ZMod p) P)
      |>.map (Ideal.Quotient.mkₐ (ZMod p) (truncIdeal t)).toLinearMap) ≤
      leadingInvImage t l P := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  obtain ⟨Q, hQ, rfl⟩ := Subalgebra.mem_map.mp ((Subalgebra.mem_toSubmodule _).mp hx)
  have hfrob : frobAlgHom p σ l Q = Q ^ p ^ l := iterateFrobenius_def _ _ _
  simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, LinearMap.mulLeft_apply, hfrob]
  rw [← sum_homogeneousComponent Q, sum_pow_char_pow, Finset.mul_sum, map_sum]
  exact Submodule.sum_mem _ fun e _ => Submodule.subset_span
    ⟨_, ⟨⟨e, homogeneousComponent_isHomogeneous e Q⟩,
      homogeneousComponent_mem_glInvariants hQ e⟩, rfl⟩

/-- **The first inequality of `layer.tex` l.153–160**, from `finrank_image_le_glInvariantsPow`:
`dim \overline{P R} ≤ (p^{d+l})^d dim \overline{P B^{p^l}}`. -/
theorem finrank_leading_le (t : σ → ℕ) (l : ℕ) (P : MvPolynomial σ (ZMod p)) :
    Module.finrank (ZMod p)
        ((Ideal.map (Ideal.Quotient.mk (truncIdeal t)) (Ideal.span {P})).restrictScalars
          (ZMod p)) ≤
      (p ^ (Fintype.card σ + l)) ^ Fintype.card σ *
        Module.finrank (ZMod p) (leadingInvImage t l P) := by
  have := finite_quotient_truncIdeal (k := ZMod p) t
  exact (finrank_image_le_glInvariantsPow p σ l t P).trans (Nat.mul_le_mul_left _
    (Submodule.finrank_mono (image_glInvariantsPow_le_leadingInvImage t l P)))

end Invariants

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
  obtain ⟨r, hr⟩ := one_add_pow_eq y w
  rw [hr, show 1 + (w : MvPolynomial σ k) * y + y ^ 2 * r - 1 - w * y = y * y * r by ring,
    two_mul]
  exact Ideal.mul_mem_right _ _ (mul_mem_fil hy hy)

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

/-! ### Detecting a weighted measure (`layer.tex` l.72–102)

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

/-- **The least vector cannot cancel** (`layer.tex` l.98–102): at the first differing position
from the top, an increase of one costs more than all lower digits. This is not the argument of
`SectionConjecture.exists_unique_substWeight` (`PartI/Detection.lean`), which bounds `P` by the
digit sum of the least vector: here all digits are bounded by `P`, and the minimum is taken
over all levels at once. -/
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
