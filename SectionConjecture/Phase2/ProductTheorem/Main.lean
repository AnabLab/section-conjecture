import SectionConjecture.Phase2.ProductTheorem.Bases
import SectionConjecture.Phase2.ProductTheorem.Comparison
import SectionConjecture.Phase2.ProductTheorem.Gluing

/-!
# Faltings' product theorem on an affine chart

The last step of the proof of the product theorem used in §8 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `08-cut.tex`, `eq:cut-product-threshold`): G. Faltings,
*Diophantine approximation on abelian varieties*, Ann. of Math. 133 (1991), Theorem 3.1; see also
J.-H. Evertse, *An explicit version of Faltings' product theorem and an improvement of Roth's
lemma*, Acta Arith. 73 (1995), Theorem 1. The version here is affine and its constant is not the
one of Evertse.

The derivatives of `P` of weighted order less than `σ` generate a linear space `V` of polynomials
of the same degrees as `P`. A component `p` of the locus of index at least `σ` is a minimal prime
over `V`. If the index is at least `σ + ε` along `p`, all elements of `V` have weighted order at
least `ε` along `p`. By `prod_weights_le` the products of the weights over any two transcendence
bases of variables modulo `p` are then comparable. For degrees that decrease fast enough this
forces the transcendence degree to be additive at each cut between blocks (`exists_bases`), and
then points can be glued along the cut (`piecewise_mem_zeroLocus`).
-/

open MvPolynomial

namespace SectionConjecture.Phase2.ProductTheorem

variable {k ι : Type} [Field k]

/-- `IsDeriv P a g` says that `g` is an iterated partial derivative of `P` of multi-order `a`. -/
inductive IsDeriv (P : MvPolynomial ι k) : (ι →₀ ℕ) → MvPolynomial ι k → Prop
  | refl : IsDeriv P 0 P
  | step {a g} (i : ι) (h : IsDeriv P a g) : IsDeriv P (a + Finsupp.single i 1) (pderiv i g)

/-- Every exponent `a` has an iterated derivative of `P` of that order. -/
theorem exists_isDeriv (P : MvPolynomial ι k) (a : ι →₀ ℕ) : ∃ g, IsDeriv P a g := by
  classical
  induction a using Finsupp.induction₂ with
  | zero => exact ⟨P, .refl⟩
  | add_single i n f _ _ ih =>
    clear * - ih
    induction n with
    | zero => simpa using ih
    | succ n ih' =>
      obtain ⟨g, hg⟩ := ih'
      rw [Finsupp.single_add, ← add_assoc]
      exact ⟨_, hg.step i⟩

/-- Translation of the variables by constants of a `k`-algebra. -/
noncomputable def translate {K : Type} [CommRing K] [Algebra k K] (x : ι → K) :
    MvPolynomial ι k →ₐ[k] MvPolynomial ι K := aeval fun i => X i + C (x i)

/-- Partial derivatives commute with translation. -/
theorem pderiv_translate {K : Type} [CommRing K] [Algebra k K] (x : ι → K) (i : ι)
    (f : MvPolynomial ι k) : pderiv i (translate x f) = translate x (pderiv i f) := by
  classical
  have hd {R : Type} [CommRing R] (g : MvPolynomial ι R) :
      pderiv i g = hasse (Finsupp.single i 1) g := by
    ext a
    simpa [MvPolynomial.coeff, coeff_pderiv, Finsupp.choose_single, mul_comm] using
      (coeff_hasse (Finsupp.single i 1) a g).symm
  have ht : translate x =
      ((MvPolynomial.translate x).restrictScalars k).comp (mapAlgHom (Algebra.ofId k K)) := by
    ext j
    simp [translate, add_comm]
  rw [ht]
  change pderiv i (MvPolynomial.translate x (map (algebraMap k K) f)) =
    MvPolynomial.translate x (map (algebraMap k K) (pderiv i f))
  rw [hd, hasse_translate, ← hd, pderiv_map]

/-- The Taylor coefficients of a derivative are, up to factors in `ℕ`, those of `P`. -/
theorem IsDeriv.exists_coeff_eq {P : MvPolynomial ι k} {a : ι →₀ ℕ} {g : MvPolynomial ι k}
    (h : IsDeriv P a g) (b : ι →₀ ℕ) : ∃ c : ℕ, c ≠ 0 ∧ ∀ (K : Type) [CommRing K] [Algebra k K]
      (x : ι → K), (translate x g).coeff b = c * (translate x P).coeff (b + a) := by
  dsimp only [MvPolynomial.coeff]
  induction h generalizing b with
  | refl => exact ⟨1, one_ne_zero, fun K _ _ x => by simp⟩
  | step i h ih =>
    obtain ⟨c, hc, hcoeff⟩ := ih (b + Finsupp.single i 1)
    refine ⟨c * (b i + 1), Nat.mul_ne_zero hc (Nat.succ_ne_zero _), fun K _ _ x => ?_⟩
    rw [← pderiv_translate, coeff_pderiv, hcoeff, add_assoc, add_comm (Finsupp.single i 1)]
    push_cast
    ring

/-- An iterated derivative of a polynomial in the box `box k w 1` is in that box. -/
theorem IsDeriv.mem_box {P : MvPolynomial ι k} {a : ι →₀ ℕ} {g : MvPolynomial ι k}
    (h : IsDeriv P a g) {w : ι → ℕ} (hP : P ∈ box k w 1) : g ∈ box k w 1 := by
  induction h with
  | refl => exact hP
  | step i h ih =>
    refine (mem_restrictSupport_iff k).mpr fun b hb j => ?_
    rw [Finset.mem_coe, mem_support_iff, coeff_pderiv] at hb
    have := (mem_restrictSupport_iff k).mp ih (mem_support_iff.mpr (left_ne_zero_of_mul hb)) j
    exact le_trans (by simp) this

variable [Fintype ι] (w : ι → ℕ)

/-- The index of `P` at `x` with respect to the weights `1 / w i` is at least `η`. -/
def IndexGE (P : MvPolynomial ι k) (x : ι → k) (η : ℝ) : Prop :=
  ∀ a ∈ (bind₁ (fun j => X j + C (x j)) P).support, η ≤ weight w a

omit [Fintype ι] in
theorem coeff_zero_translate (g : MvPolynomial ι k) (x : ι → k) :
    (translate x g).coeff 0 = aeval x g := by
  have ht : translate x = MvPolynomial.translate x := by
    ext i
    simp [translate, add_comm]
  change constantCoeff (translate x g) = eval x g
  rw [ht, MvPolynomial.constantCoeff_translate]

/-- The index is at least `η` where all derivatives of weighted order less than `η` vanish. -/
theorem indexGE_iff [CharZero k] (P : MvPolynomial ι k) (x : ι → k) (η : ℝ) :
    IndexGE w P x η ↔ ∀ a g, IsDeriv P a g → weight w a < η → aeval x g = 0 := by
  constructor
  · intro h a g hg ha
    obtain ⟨c, -, hc⟩ := hg.exists_coeff_eq 0
    rw [← coeff_zero_translate, hc k x, zero_add]
    have : (translate x P).coeff a = 0 := by
      by_contra hne
      exact (h a (mem_support_iff.mpr hne)).not_gt ha
    rw [this, mul_zero]
  · intro h a ha
    by_contra hlt
    obtain ⟨g, hg⟩ := exists_isDeriv P a
    obtain ⟨c, hc0, hc⟩ := hg.exists_coeff_eq 0
    have h1 := h a g hg (not_le.mp hlt)
    rw [← coeff_zero_translate, hc k x, zero_add] at h1
    exact (mem_support_iff.mp ha)
      ((mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hc0))

/-- **The product theorem on an affine chart, for one cut between the blocks.** Let `P` have
degree at most `D (l i)` in each variable `X i` of block `l i`, and let the degrees `D` decrease
at least by the factor `A > compareConst` from each block to the next. The zero locus of a prime
that is a component of the locus of index at least `σ`, and along which the index is at least
`σ + ε`, is closed under gluing two points along a cut between the blocks. -/
theorem piecewise_mem_of_common_component [CharZero k] [IsAlgClosed k] [Nonempty ι] {r : ℕ}
    (l : ι → Fin r) (D : Fin r → ℕ) (hD : ∀ j, 0 < D j) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {A : ℕ} (hA : compareConst (Fintype.card ι) ε < A) (hsep : ∀ j i, j < i → A * D i ≤ D j)
    (P : MvPolynomial ι k) (hP : ∀ a ∈ P.support, ∀ i, a i ≤ D (l i)) (σ : ℝ)
    (p : Ideal (MvPolynomial ι k))
    (hp : (vanishingIdeal k {x | IndexGE (fun i => D (l i)) P x σ}).IsMinimalPrime p)
    (hp' : vanishingIdeal k {x | IndexGE (fun i => D (l i)) P x (σ + ε)} ≤ p) (j : ℕ)
    {x y : ι → k} (hx : x ∈ MvPolynomial.zeroLocus k p) (hy : y ∈ MvPolynomial.zeroLocus k p) :
    (fun i => if (l i : ℕ) < j then x i else y i) ∈ MvPolynomial.zeroLocus k p := by
  classical
  have : p.IsPrime := hp.1.1
  let w : ι → ℕ := fun i => D (l i)
  let G : Set (MvPolynomial ι k) := {g | ∃ a, IsDeriv P a g ∧ weight w a < σ}
  let V : Submodule k (MvPolynomial ι k) := Submodule.span k G
  have hPbox : P ∈ box k w 1 := (mem_restrictSupport_iff k).mpr fun a ha i => by
    rw [one_mul]
    exact hP a ha i
  have hV : V ≤ box k w 1 := Submodule.span_le.mpr fun g ⟨a, hg, _⟩ => hg.mem_box hPbox
  have hspan : Ideal.span (V : Set (MvPolynomial ι k)) = Ideal.span G := by
    refine le_antisymm (Ideal.span_le.mpr fun v hv => ?_) (Ideal.span_mono Submodule.subset_span)
    have : V ≤ (Ideal.span G).restrictScalars k := Submodule.span_le.mpr Ideal.subset_span
    exact this hv
  have hrad : vanishingIdeal k {x | IndexGE w P x σ} = (Ideal.span G).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), zeroLocus_span]
    congr 1
    ext z
    rw [Set.mem_ofPred_eq, indexGE_iff]
    exact ⟨fun h g ⟨a, hg, ha⟩ => h a g hg ha, fun h a g hg ha => h g ⟨a, hg, ha⟩⟩
  have hmin : (Ideal.span (V : Set (MvPolynomial ι k))).IsMinimalPrime p := by
    rw [hspan]
    change (vanishingIdeal k {x | IndexGE w P x σ}).IsMinimalPrime p at hp
    rw [hrad] at hp
    exact ⟨⟨this, Ideal.le_radical.trans hp.1.2⟩, fun q hq hqp =>
      hp.2 ⟨hq.1, hq.1.isRadical.radical_le_iff.mpr hq.2⟩ hqp⟩
  have hchar : CharZero (MvPolynomial ι k ⧸ p) :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  -- the Taylor coefficients of `P` at the generic point
  have hcoeff (e : ι →₀ ℕ) (he : weight w e < σ + ε) :
      (translate (var p) P).coeff e = 0 := by
    obtain ⟨g, hg⟩ := exists_isDeriv P e
    have hgp : g ∈ p := hp' fun z hz => (indexGE_iff w P z _).mp hz e g hg he
    obtain ⟨c, hc0, hc⟩ := hg.exists_coeff_eq 0
    have h1 := hc _ (var p)
    have h2 : (translate (var p) g).coeff 0 = 0 :=
      (constantCoeff_genericTaylor p g).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hgp)
    rw [h2, zero_add] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hc0)
  have hVT : V ≤ (taylorIdeal w ε p).restrictScalars k := by
    refine Submodule.span_le.mpr ?_
    rintro g ⟨a, hg, ha⟩
    refine (mem_taylorIdeal w ε p).mpr fun b hb => ?_
    obtain ⟨c, -, hc⟩ := hg.exists_coeff_eq b
    refine (hc _ (var p)).trans ?_
    rw [hcoeff _ (by rw [weight_add]; linarith), mul_zero]
  have hApos : 0 < A := by
    have : (0 : ℝ) ≤ compareConst (Fintype.card ι) ε := by
      unfold compareConst
      positivity
    exact_mod_cast this.trans_lt hA
  rcases exists_bases (varMatroid p) (varMatroid_ground p) l D hD hApos hsep with
    ⟨B, B', hB, hB', hcard, hle⟩ | ⟨B, hB, hcut⟩
  · exfalso
    have h := prod_weights_le w (fun i => hD _) hε hε₁ p V hV hVT hmin
      (algebraicIndependent_of_indep p hB.indep) (isAlgebraic_of_isBase p hB') hcard
      (height_add_card p hB)
    have hpos : (0 : ℝ) < (∏ i ∈ B', w i : ℕ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun i _ => hD _)
    have h' : (A : ℝ) * (∏ i ∈ B', w i : ℕ) ≤ (∏ i ∈ B, w i : ℕ) := by exact_mod_cast hle
    exact ((mul_lt_mul_of_pos_right hA hpos).trans_le (h'.trans h)).false
  · have h := piecewise_mem_zeroLocus p (S := {i | (l i : ℕ) < j}) hB (hcut j).1 (hcut j).2 hx hy
    have he : (fun i => if (l i : ℕ) < j then x i else y i) =
        Set.piecewise {i | (l i : ℕ) < j} x y := by
      funext i
      by_cases hi : (l i : ℕ) < j <;> simp [Set.piecewise, hi]
    rw [he]
    exact h

end SectionConjecture.Phase2.ProductTheorem
