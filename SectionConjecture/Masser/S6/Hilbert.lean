import SectionConjecture.Masser.S0.Embedded
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic
import SectionConjecture.Masser.S6.Hilbert.HilbertPoly
import SectionConjecture.Masser.S6.Hilbert.Growth
import SectionConjecture.Masser.S6.Hilbert.Bounds
import Mathlib.RingTheory.GradedAlgebra.Radical

/-!
# S6a. Hilbert functions, dimension and degree of subsets of `ℙ^σ(ℂ)`

For `S ⊆ ℙ^σ(ℂ)`, `hilbertFn S ν` is the dimension of the space of homogeneous
polynomials of degree `ν` modulo those vanishing on `S`, i.e. the Hilbert function of the
homogeneous vanishing ideal `I(S)`. Dimension and degree are read off its growth
(Hilbert polynomial `deg S · ν^dim / dim! + …`).

References: Hartshorne, *Algebraic Geometry*, I.7 (Thm 7.5, Hilbert polynomial);
Masser–Wüstholz, *Fields of large transcendence degree…*, Invent. Math. 72 (1983),
Ch. 2; Chardin, *Une majoration de la fonction de Hilbert…*, Bull. SMF 117 (1989)
(upper bound `H(S; ν) ≤ deg S · C(ν + dim, dim)`); Waldschmidt, *Diophantine
approximation on linear algebraic groups* (2000), §5.1 and Ch. 8.

## Proofs

`hilbertFn S` is the Hilbert function `hf` of the homogeneous ideal `vanishingIdeal S`
spanned by the forms vanishing on `S`. It is eventually a polynomial by Macaulay's
theorem and Dickson's lemma (`Masser.Hilbert.exists_poly_hf`), so `dim S` is the degree
of the Hilbert polynomial and `deg S` is `dim! ×` its leading coefficient, a positive
integer by finite differences. For `S` irreducible, multiplication by a form `p` not
vanishing on `S` is injective modulo `I(S)`, which gives `dim_inter_lt`. For `S`
irreducible and closed, `I(S)` is prime and `Masser.Hilbert.prime_bounds` (graded
Noether normalization and Chardin's argument) identifies `dim S` and `deg S` and gives
the two bounds.
-/

open scoped SectionConjecture.Masser.Hilbert

open MvPolynomial Filter

namespace SectionConjecture.Masser.PS

noncomputable section

variable {σ : Type} [Fintype σ]

/-- Evaluation at the representative, on homogeneous polynomials of degree `ν`. -/
def evalLin (x : PS σ) (ν : ℕ) : homogeneousSubmodule σ ℂ ν →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval x.rep).toLinearMap.comp (homogeneousSubmodule σ ℂ ν).subtype

/-- Homogeneous polynomials of degree `ν` vanishing on `S`. -/
def vanishing (S : Set (PS σ)) (ν : ℕ) : Submodule ℂ (homogeneousSubmodule σ ℂ ν) :=
  ⨅ x ∈ S, LinearMap.ker (evalLin x ν)

/-- The Hilbert function of `S`. -/
def hilbertFn (S : Set (PS σ)) (ν : ℕ) : ℕ :=
  Module.finrank ℂ (homogeneousSubmodule σ ℂ ν ⧸ vanishing S ν)

/-- Projective dimension: the growth exponent of the Hilbert function. -/
def dim (S : Set (PS σ)) : ℕ :=
  sInf {d : ℕ | ∃ C : ℝ, ∀ ν : ℕ, (hilbertFn S ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ d}

/-- Degree: `dim! ×` the leading coefficient of the Hilbert polynomial. -/
def deg (S : Set (PS σ)) : ℝ :=
  limsup (fun ν : ℕ => ((dim S).factorial : ℝ) * hilbertFn S ν / (ν : ℝ) ^ dim S) atTop

open SectionConjecture.Masser.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

section API

scoped instance (ν : ℕ) : Module.Finite ℂ (homogeneousSubmodule σ ℂ ν) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ ν)

lemma mem_vanishing {S : Set (PS σ)} {ν : ℕ} {p : homogeneousSubmodule σ ℂ ν} :
    p ∈ vanishing S ν ↔ ∀ x ∈ S, eval x.rep (p : MvPolynomial σ ℂ) = 0 := by
  simp [vanishing, Submodule.mem_iInf, evalLin]

lemma vanishing_anti {S T : Set (PS σ)} (h : S ⊆ T) (ν : ℕ) : vanishing T ν ≤ vanishing S ν :=
  fun _ hp => mem_vanishing.mpr fun x hx => mem_vanishing.mp hp x (h hx)

/-- The homogeneous vanishing ideal of `S`. -/
def vanishingIdeal (S : Set (PS σ)) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span {p | ∃ n, p.IsHomogeneous n ∧ ∀ x ∈ S, eval x.rep p = 0}

lemma eval_eq_zero_of_mem_vanishingIdeal {S : Set (PS σ)} {p : MvPolynomial σ ℂ}
    (hp : p ∈ vanishingIdeal S) {x : PS σ} (hx : x ∈ S) : eval x.rep p = 0 := by
  have : vanishingIdeal S ≤ RingHom.ker (eval x.rep) :=
    Ideal.span_le.mpr fun q ⟨_, _, hq⟩ => hq x hx
  exact this hp

lemma mem_vanishingIdeal_of_isHomogeneous {S : Set (PS σ)} {p : MvPolynomial σ ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) (h : ∀ x ∈ S, eval x.rep p = 0) : p ∈ vanishingIdeal S :=
  Ideal.subset_span ⟨n, hp, h⟩

lemma homogPart_vanishingIdeal (S : Set (PS σ)) (ν : ℕ) :
    homogPart (vanishingIdeal S) ν = vanishing S ν := by
  ext p
  rw [mem_homogPart, mem_vanishing]
  exact ⟨fun h x hx => eval_eq_zero_of_mem_vanishingIdeal h hx,
    fun h => mem_vanishingIdeal_of_isHomogeneous p.2 h⟩

lemma hilbertFn_eq_hf (S : Set (PS σ)) : hilbertFn S = hf (vanishingIdeal S) := by
  funext ν
  rw [hilbertFn, hf, homogPart_vanishingIdeal]

lemma isHomogeneous_vanishingIdeal (S : Set (PS σ)) :
    (vanishingIdeal S).IsHomogeneous (homogeneousSubmodule σ ℂ) :=
  Ideal.homogeneous_span _ _ fun _ ⟨n, hn, _⟩ => ⟨n, (mem_homogeneousSubmodule n _).mpr hn⟩

lemma mem_zeroLocus_singleton {p : MvPolynomial σ ℂ} {x : PS σ} :
    x ∈ zeroLocus {p} ↔ eval x.rep p = 0 := by
  simp [zeroLocus]

lemma isClosed_zeroLocus_singleton {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n) :
    IsClosed (zeroLocus {p}) := by
  rw [← isOpen_compl_iff]
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, n, hp, ?_⟩
  ext x
  simp [zeroLocus]

lemma exists_rep_ne_zero (x : PS σ) : ∃ i, x.rep i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact rep_ne_zero x (funext h)

lemma X_notMem_vanishingIdeal {S : Set (PS σ)} {x : PS σ} (hx : x ∈ S) {i : σ}
    (hi : x.rep i ≠ 0) : X i ∉ vanishingIdeal S := fun h =>
  hi (by simpa using eval_eq_zero_of_mem_vanishingIdeal h hx)

lemma one_le_hilbertFn {S : Set (PS σ)} (hS : S.Nonempty) (ν : ℕ) : 1 ≤ hilbertFn S ν := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨i, hi⟩ := exists_rep_ne_zero x
  have hmem : (⟨X i ^ ν, isHomogeneous_X_pow i ν⟩ : homogeneousSubmodule σ ℂ ν) ∉
      vanishing S ν := by
    rw [mem_vanishing]
    intro h
    have := h x hx
    simp only [map_pow, eval_X] at this
    exact hi (pow_eq_zero_iff'.mp this).1
  have : Nontrivial (homogeneousSubmodule σ ℂ ν ⧸ vanishing S ν) :=
    nontrivial_of_ne (Submodule.Quotient.mk _) 0
      (fun h => hmem ((Submodule.Quotient.mk_eq_zero _).mp h))
  exact Module.finrank_pos

/-- Forms not vanishing on a preirreducible set are non-zero-divisors modulo `I(S)`. -/
lemma eval_eq_zero_of_mul {S : Set (PS σ)} (hS : IsPreirreducible S) {p q : MvPolynomial σ ℂ}
    {m n : ℕ} (hp : p.IsHomogeneous m) (hq : q.IsHomogeneous n) (hne : ¬S ⊆ zeroLocus {p})
    (h : ∀ x ∈ S, eval x.rep (p * q) = 0) : ∀ x ∈ S, eval x.rep q = 0 := by
  have hsub : S ⊆ zeroLocus {p} ∪ zeroLocus {q} := fun x hx => by
    have := h x hx
    rw [map_mul, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact Or.inl (mem_zeroLocus_singleton.mpr h1)
    · exact Or.inr (mem_zeroLocus_singleton.mpr h1)
  rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hS) _ _
    (isClosed_zeroLocus_singleton hp) (isClosed_zeroLocus_singleton hq) hsub with h1 | h1
  · exact absurd h1 hne
  · exact fun x hx => mem_zeroLocus_singleton.mp (h1 hx)

lemma isPrime_vanishingIdeal {S : Set (PS σ)} (hS : IsIrreducible S) :
    (vanishingIdeal S).IsPrime := by
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨i, hi⟩ := exists_rep_ne_zero x
  refine Ideal.IsHomogeneous.isPrime_of_homogeneous_mem_or_mem
    (isHomogeneous_vanishingIdeal S) ?_ ?_
  · exact fun h => X_notMem_vanishingIdeal hx hi (h ▸ Submodule.mem_top)
  · rintro p q ⟨m, hm⟩ ⟨n, hn⟩ hpq
    rw [mem_homogeneousSubmodule] at hm hn
    by_cases hp : S ⊆ zeroLocus {p}
    · exact Or.inl (mem_vanishingIdeal_of_isHomogeneous hm fun x hx =>
        mem_zeroLocus_singleton.mp (hp hx))
    · exact Or.inr (mem_vanishingIdeal_of_isHomogeneous hn (eval_eq_zero_of_mul
        hS.isPreirreducible hm hn hp fun x hx => eval_eq_zero_of_mem_vanishingIdeal hpq hx))

/-- The Hilbert polynomial of `S`, together with the identification of `dim` and `deg`. -/
lemma exists_hilbertPoly' (S : Set (PS σ)) :
    ∃ P : Polynomial ℚ, ∃ N : ℕ, ∀ ν ≥ N, (hilbertFn S ν : ℚ) = P.eval (ν : ℚ) := by
  rw [hilbertFn_eq_hf]
  exact exists_poly_hf _

lemma dim_eq_natDegree {S : Set (PS σ)} (hS : S.Nonempty) {P : Polynomial ℚ} {N : ℕ}
    (hP : ∀ ν ≥ N, (hilbertFn S ν : ℚ) = P.eval (ν : ℚ)) : dim S = P.natDegree :=
  growth_eq_natDegree hP (ne_zero_of_one_le hP (one_le_hilbertFn hS))

lemma deg_eq_leadingCoeff {S : Set (PS σ)} (hS : S.Nonempty) {P : Polynomial ℚ} {N : ℕ}
    (hP : ∀ ν ≥ N, (hilbertFn S ν : ℚ) = P.eval (ν : ℚ)) :
    deg S = (P.natDegree.factorial : ℝ) * (P.leadingCoeff : ℝ) := by
  have ht := (tendsto_div_pow hP).const_mul (P.natDegree.factorial : ℝ)
  rw [deg, dim_eq_natDegree hS hP]
  have : (fun ν : ℕ => (P.natDegree.factorial : ℝ) * hilbertFn S ν / (ν : ℝ) ^ P.natDegree) =
      fun ν => (P.natDegree.factorial : ℝ) * ((hilbertFn S ν : ℝ) / (ν : ℝ) ^ P.natDegree) :=
    funext fun ν => mul_div_assoc _ _ _
  rw [this, ht.limsup_eq]

/-- Multiplication by a form `p` of degree `n` not vanishing on the preirreducible `S`. -/
lemma hilbertFn_inter_add_le {S : Set (PS σ)} (hS : IsPreirreducible S) {p : MvPolynomial σ ℂ}
    {n : ℕ} (hp : p.IsHomogeneous n) (hne : ¬S ⊆ zeroLocus {p}) {ν : ℕ} (hν : n ≤ ν) :
    hilbertFn (S ∩ zeroLocus {p}) ν + hilbertFn S (ν - n) ≤ hilbertFn S ν := by
  set A := vanishing S ν
  set B := vanishing (S ∩ zeroLocus {p}) ν
  have hAB : A ≤ B := vanishing_anti Set.inter_subset_left ν
  let μ : homogeneousSubmodule σ ℂ (ν - n) →ₗ[ℂ] homogeneousSubmodule σ ℂ ν :=
    LinearMap.codRestrict _ ((LinearMap.mulLeft ℂ p).comp (homogeneousSubmodule σ ℂ _).subtype)
      fun w => by
        have := hp.mul w.2
        rw [show n + (ν - n) = ν by omega] at this
        exact this
  let φ := A.mkQ ∘ₗ μ
  let π := A.factor hAB
  have hker : LinearMap.ker φ = vanishing S (ν - n) := by
    ext w
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, A, mem_vanishing]
    constructor
    · intro h
      exact eval_eq_zero_of_mul hS hp w.2 hne h
    · intro h x hx
      change eval x.rep (p * w) = 0
      rw [map_mul, h x hx, mul_zero]
  have hrange : LinearMap.range φ ≤ LinearMap.ker π := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    show Submodule.factor hAB (A.mkQ (μ w)) = 0
    rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_vanishing]
    intro x hx
    change eval x.rep (p * w) = 0
    rw [map_mul, mem_zeroLocus_singleton.mp hx.2, zero_mul]
  have h1 := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr (Submodule.factor_surjective hAB), finrank_top] at h1
  have h2 : Module.finrank ℂ (LinearMap.range φ) = hilbertFn S (ν - n) := by
    rw [← (LinearMap.quotKerEquivRange φ).finrank_eq, hilbertFn, hker]
  have h3 := Submodule.finrank_mono hrange
  calc hilbertFn (S ∩ zeroLocus {p}) ν + hilbertFn S (ν - n)
      = Module.finrank ℂ (_ ⧸ B) + Module.finrank ℂ (LinearMap.range φ) := by rw [h2]; rfl
    _ ≤ Module.finrank ℂ (_ ⧸ B) + Module.finrank ℂ (LinearMap.ker π) := by omega
    _ = Module.finrank ℂ (_ ⧸ A) := h1
    _ = hilbertFn S ν := rfl

end API

/-- Hilbert: the Hilbert function is eventually a polynomial. -/
theorem exists_hilbertPoly (S : Set (PS σ)) :
    ∃ P : Polynomial ℚ, ∀ᶠ ν in atTop, (hilbertFn S ν : ℚ) = P.eval (ν : ℚ) := by
  obtain ⟨P, N, hP⟩ := exists_hilbertPoly' S
  exact ⟨P, eventually_atTop.mpr ⟨N, hP⟩⟩

/-- The degree of a nonempty set is a positive integer. -/
theorem exists_deg_eq (S : Set (PS σ)) (hS : S.Nonempty) :
    ∃ n : ℕ, 0 < n ∧ deg S = n := by
  obtain ⟨P, N, hP⟩ := exists_hilbertPoly' S
  obtain ⟨n, hn, hn'⟩ :=
    exists_nat_factorial_mul_leadingCoeff hP (ne_zero_of_one_le hP (one_le_hilbertFn hS))
  refine ⟨n, hn, ?_⟩
  rw [deg_eq_leadingCoeff hS hP]
  have := congrArg (Rat.cast : ℚ → ℝ) hn'
  push_cast at this
  exact this

theorem hilbertFn_closure (S : Set (PS σ)) : hilbertFn (closure S) = hilbertFn S := by
  have : ∀ ν, vanishing (closure S) ν = vanishing S ν := by
    intro ν
    refine le_antisymm (vanishing_anti subset_closure ν) fun p hp => ?_
    have hsub : S ⊆ zeroLocus {(p : MvPolynomial σ ℂ)} := fun x hx =>
      mem_zeroLocus_singleton.mpr (mem_vanishing.mp hp x hx)
    have hcl := closure_minimal hsub (isClosed_zeroLocus_singleton p.2)
    exact mem_vanishing.mpr fun x hx => mem_zeroLocus_singleton.mp (hcl hx)
  funext ν
  rw [hilbertFn, hilbertFn, this]

section Prime

/-- The output of `prime_bounds` for an irreducible closed set, with `r = dim S` and
`e = deg S`. -/
lemma prime_data (S : Set (PS σ)) (hi : IsIrreducible S) :
    ∃ e : ℕ, deg S = e ∧ (∀ ν, (ν + dim S).choose (dim S) ≤ hilbertFn S ν) ∧
      (∀ ν, hilbertFn S ν ≤ e * (ν + dim S).choose (dim S)) := by
  obtain ⟨x, hx⟩ := hi.nonempty
  obtain ⟨i, hi'⟩ := exists_rep_ne_zero x
  obtain ⟨r, e, he, hlow, hup, hlow'⟩ := prime_bounds (vanishingIdeal S)
    (isPrime_vanishingIdeal hi) (isHomogeneous_vanishingIdeal S)
    ⟨i, X_notMem_vanishingIdeal hx hi'⟩
  rw [← hilbertFn_eq_hf] at hlow hup hlow'
  obtain ⟨P, N, hP⟩ := exists_hilbertPoly' S
  have hS : S.Nonempty := hi.nonempty
  have hP0 := ne_zero_of_one_le hP (one_le_hilbertFn hS)
  -- the binomial coefficients as Hilbert polynomials
  have hG : ∀ j : ℕ, ∀ ν ≥ j, (((ν + r - j).choose r : ℕ) : ℚ) =
      (Polynomial.preHilbertPoly ℚ r j).eval (ν : ℚ) := fun j ν hν =>
    (Polynomial.preHilbertPoly_eq_choose_add_sub ℚ r (by omega)).symm
  have hG0 : ∀ ν ≥ 0, (((fun ν => (ν + r).choose r) ν : ℕ) : ℚ) =
      (Polynomial.preHilbertPoly ℚ r 0).eval (ν : ℚ) := fun ν hν => by
    simpa using hG 0 ν hν
  have hdegG : ∀ j, (Polynomial.preHilbertPoly ℚ r j).natDegree = r := fun j =>
    Polynomial.natDegree_preHilbertPoly ℚ r j
  have hlcG : ∀ j, (Polynomial.preHilbertPoly ℚ r j).leadingCoeff = (r.factorial : ℚ)⁻¹ :=
    fun j => Polynomial.leadingCoeff_preHilbertPoly ℚ r j
  have hG00 : Polynomial.preHilbertPoly ℚ r 0 ≠ 0 := fun h => by
    have := hlcG 0
    rw [h, Polynomial.leadingCoeff_zero] at this
    exact (inv_ne_zero (by exact_mod_cast r.factorial_ne_zero)) this.symm
  have hd1 : P.natDegree ≤ r := by
    have := natDegree_le_of_le hP hP0 hG0 (c := e) fun ν => by exact_mod_cast hup ν
    rwa [hdegG] at this
  have hd2 : r ≤ P.natDegree := by
    have := natDegree_le_of_le hG0 hG00 hP (c := 1) fun ν => by
      rw [one_mul]; exact_mod_cast hlow ν
    rwa [hdegG] at this
  have hdeg : P.natDegree = r := le_antisymm hd1 hd2
  have hdim : dim S = r := by rw [dim_eq_natDegree hS hP, hdeg]
  have hl1 : (P.leadingCoeff : ℝ) ≤ e * (r.factorial : ℝ)⁻¹ := by
    have := leadingCoeff_le_of_le hP hG0 (c := e) (K := 0) (by rw [hdeg, hdegG])
      fun ν _ => by exact_mod_cast hup ν
    rw [hlcG] at this
    push_cast at this
    exact this
  have hl2 : (r.factorial : ℝ)⁻¹ ≤ (e : ℝ)⁻¹ * P.leadingCoeff := by
    have := leadingCoeff_le_of_le (f := fun ν => (ν + r - e).choose r) (hG e) hP
      (c := (e : ℝ)⁻¹) (by rw [hdeg, hdegG]) fun ν hν => by
        have he' : (0 : ℝ) < e := by exact_mod_cast he
        rw [le_inv_mul_iff₀ he']
        exact_mod_cast hlow' ν hν
    rw [hlcG] at this
    push_cast at this
    exact this
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  refine ⟨e, ?_, fun ν => hdim ▸ hlow ν, fun ν => hdim ▸ hup ν⟩
  rw [deg_eq_leadingCoeff hS hP, hdeg]
  rw [le_inv_mul_iff₀ he'] at hl2
  have h1 : (r.factorial : ℝ) * P.leadingCoeff ≤ e := by
    calc (r.factorial : ℝ) * P.leadingCoeff ≤ r.factorial * (e * (r.factorial : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hl1 hfac.le
      _ = e := by field_simp
  have h2 : (e : ℝ) ≤ r.factorial * P.leadingCoeff := by
    calc (e : ℝ) = e * (r.factorial : ℝ)⁻¹ * r.factorial := by field_simp
      _ ≤ P.leadingCoeff * r.factorial := mul_le_mul_of_nonneg_right hl2 hfac.le
      _ = _ := mul_comm _ _
  linarith

end Prime

/-- Chardin's bound (for irreducible closed `S`). -/
theorem hilbertFn_le (S : Set (PS σ)) (hS : IsClosed S) (hi : IsIrreducible S) (ν : ℕ) :
    (hilbertFn S ν : ℝ) ≤ deg S * (ν + dim S).choose (dim S) := by
  obtain ⟨e, he, -, hup⟩ := prime_data S hi
  rw [he]
  exact_mod_cast hup ν

/-- Lower bound by Noether normalization (for irreducible closed `S`). -/
theorem choose_le_hilbertFn (S : Set (PS σ)) (hS : IsClosed S) (hi : IsIrreducible S)
    (ν : ℕ) : (ν + dim S).choose (dim S) ≤ hilbertFn S ν :=
  (prime_data S hi).choose_spec.2.1 ν

/-- A hypersurface not containing an irreducible closed set cuts its dimension. -/
theorem dim_inter_lt (S : Set (PS σ)) (hS : IsClosed S) (hi : IsIrreducible S)
    (p : MvPolynomial σ ℂ) (n : ℕ) (hp : p.IsHomogeneous n) (hne : ¬S ⊆ zeroLocus {p})
    (hdim : 0 < dim S) : dim (S ∩ zeroLocus {p}) < dim S := by
  obtain ⟨P, N, hP⟩ := exists_hilbertPoly' S
  have hD := dim_eq_natDegree hi.nonempty hP
  have hP0 := ne_zero_of_one_le hP (one_le_hilbertFn hi.nonempty)
  set Q : Polynomial ℚ := P - P.comp (Polynomial.X - Polynomial.C (n : ℚ))
  have hQdeg : Q.natDegree < P.natDegree := by
    by_cases hQ0 : Q = 0
    · rw [hQ0, Polynomial.natDegree_zero]; omega
    have hlin : (Polynomial.X - Polynomial.C (n : ℚ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    have hcd : (P.comp (Polynomial.X - Polynomial.C (n : ℚ))).natDegree = P.natDegree := by
      rw [Polynomial.natDegree_comp, hlin, mul_one]
    refine Polynomial.natDegree_lt_natDegree hQ0 (Polynomial.degree_sub_lt ?_ hP0 ?_)
    · rw [Polynomial.degree_eq_natDegree hP0, Polynomial.degree_eq_natDegree, hcd]
      intro h
      rw [h, Polynomial.natDegree_zero] at hcd
      omega
    · rw [Polynomial.leadingCoeff_comp (by omega), Polynomial.leadingCoeff_X_sub_C, one_pow,
        mul_one]
  have hle : ∀ ν ≥ N + n, (hilbertFn (S ∩ zeroLocus {p}) ν : ℝ) ≤
      (Q.map (algebraMap ℚ ℝ)).eval (ν : ℝ) := by
    intro ν hν
    have h := hilbertFn_inter_add_le hi.isPreirreducible hp hne (show n ≤ ν by omega)
    rw [Polynomial.eval_natCast_map]
    have e1 := hP ν (by omega)
    have e2 := hP (ν - n) (by omega)
    have hQe : Q.eval (ν : ℚ) = P.eval (ν : ℚ) - P.eval ((ν - n : ℕ) : ℚ) := by
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X,
        Polynomial.eval_C]
      rw [Nat.cast_sub (by omega)]
    rw [hQe, ← e1, ← e2]
    have : (hilbertFn (S ∩ zeroLocus {p}) ν : ℚ) ≤
        (hilbertFn S ν : ℚ) - (hilbertFn S (ν - n) : ℚ) := by
      rw [le_sub_iff_add_le]; exact_mod_cast h
    have := congrArg (Rat.cast : ℚ → ℝ) (show _ = _ from rfl : (hilbertFn S ν : ℚ) = _)
    simp only [eq_ratCast, Rat.cast_sub, Rat.cast_natCast]
    rw [le_sub_iff_add_le]
    exact_mod_cast h
  have hg := growth_le_of_eventually_le (Polynomial.natDegree_map _).le hle
  change dim (S ∩ zeroLocus {p}) ≤ Q.natDegree at hg
  omega

end

end SectionConjecture.Masser.PS
