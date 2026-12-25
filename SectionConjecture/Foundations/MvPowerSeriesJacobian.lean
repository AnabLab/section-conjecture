import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Chain rule, first-order terms and Frobenius for multivariate power series

General facts about substitution in Mathlib's `MvPowerSeries`, used for the formal group laws of
Lemma 2.2 (`manuscript/intnorms.tex`, lines 113–126): the expansion of `φ(F(X, Y))` to first order
in `Y`, the invertibility of the matrix `∂F/∂Y(X, 0)`, and `F(X, Y)^p = F^(p)(X^p, Y^p)` in
characteristic `p`.

* `MvPowerSeries.pderiv_subst_eq_sum`: the chain rule `∂_k (f(a)) = ∑_l (∂_l f)(a) ∂_k a_l`.
* `MvPowerSeries.killCompl_subst`: setting variables to `0` commutes with substitution.
* `MvPowerSeries.le_order_subst_sub_subst`: if `a ≡ b` modulo terms of degree `2`, then
  `f(a) ≡ f(b)` modulo terms of degree `ord f + 1`.
* `MvPowerSeries.eq_X_of_subst_self`: if `f(f(X)) = f(X)` and `f ≡ X` modulo terms of degree `2`,
  then `f = X`.
* `MvPowerSeries.isUnit_matrix_iff`: a square matrix of power series is invertible if and only if
  its matrix of constant coefficients is.
* `MvPowerSeries.subst_expand_of_expChar`: in characteristic `p`, `f(X^p)` at `a` is the
  `p`-expansion of `f` at `a^(p)`, the tuple `a` with Frobenius applied to its coefficients.
-/

noncomputable section

namespace MvPowerSeries

variable {σ τ R : Type*} [CommRing R]

open WithPiTopology in
/-- Partial derivatives of power series are continuous for the topology of coefficientwise
convergence. Used for the chain rule `MvPowerSeries.pderiv_subst_eq_sum` (Lemma 2.2,
`manuscript/intnorms.tex` l.113–126). -/
theorem WithPiTopology.continuous_pderiv [TopologicalSpace R] [ContinuousMul R] (i : σ) :
    Continuous (pderiv (R := R) i : MvPowerSeries σ R → MvPowerSeries σ R) := by
  refine continuous_pi fun d => ?_
  show Continuous fun f : MvPowerSeries σ R => coeff d (pderiv i f)
  simp_rw [coeff_pderiv]
  exact (WithPiTopology.continuous_coeff R _).mul continuous_const

open WithPiTopology in
/-- **The chain rule** for substitution: `∂_k (f(a)) = ∑_l (∂_l f)(a) ∂_k a_l`. Used for the
first-order expansion of `φ(F(X, Y))` in Lemma 2.2 (`manuscript/intnorms.tex` l.113–126).

Proof: both sides are continuous in `f` and additive, and agree on polynomials by the Leibniz
rule; polynomials are dense. -/
theorem pderiv_subst_eq_sum [Fintype σ] {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (k : τ) (f : MvPowerSeries σ R) :
    pderiv k (subst a f) = ∑ l, subst a (pderiv l f) * pderiv k (a l) := by
  classical
  let : UniformSpace R := ⊥
  have h0 : subst a (0 : MvPowerSeries σ R) = 0 := by rw [← substAlgHom_apply ha, map_zero]
  have h1 : subst a (1 : MvPowerSeries σ R) = 1 := by rw [← substAlgHom_apply ha, map_one]
  have hL : Continuous fun f : MvPowerSeries σ R => pderiv k (subst a f) :=
    (WithPiTopology.continuous_pderiv k).comp (continuous_subst ha)
  have hR : Continuous fun f : MvPowerSeries σ R => ∑ l, subst a (pderiv l f) * pderiv k (a l) :=
    continuous_finsetSum _ fun l _ =>
      ((continuous_subst ha).comp (WithPiTopology.continuous_pderiv l)).mul continuous_const
  have key : ∀ q : MvPolynomial σ R, pderiv k (subst a (q : MvPowerSeries σ R)) =
      ∑ l, subst a (pderiv l (q : MvPowerSeries σ R)) * pderiv k (a l) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [MvPolynomial.coe_C, subst_C, h0]
    | add q₁ q₂ h₁ h₂ =>
      simp only [MvPolynomial.coe_add, subst_add ha, map_add, h₁, h₂, add_mul,
        Finset.sum_add_distrib]
    | mul_X q n h =>
      have hX : ∑ l, subst a (pderiv l (X n : MvPowerSeries σ R)) * pderiv k (a l) =
          pderiv k (a n) := by
        rw [Finset.sum_eq_single n]
        · rw [pderiv_X_self, h1, one_mul]
        · intro l _ hl
          rw [pderiv_X_of_ne (Ne.symm hl), h0, zero_mul]
        · intro hn
          exact absurd (Finset.mem_univ n) hn
      calc pderiv k (subst a ((q * MvPolynomial.X n : MvPolynomial σ R) : MvPowerSeries σ R))
          = subst a q * pderiv k (a n) + a n * pderiv k (subst a (q : MvPowerSeries σ R)) := by
            rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul ha, subst_X ha,
              Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        _ = subst a q * ∑ l, subst a (pderiv l (X n : MvPowerSeries σ R)) * pderiv k (a l) +
            a n * ∑ l, subst a (pderiv l (q : MvPowerSeries σ R)) * pderiv k (a l) := by
            rw [hX, h]
        _ = ∑ l, subst a (pderiv l ((q * MvPolynomial.X n : MvPolynomial σ R) :
              MvPowerSeries σ R)) * pderiv k (a l) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, Derivation.leibniz, smul_eq_mul,
              smul_eq_mul, subst_add ha, subst_mul ha, subst_mul ha, subst_X ha]
            ring
  exact congrFun (WithPiTopology.denseRange_toMvPowerSeries.equalizer hL hR (funext key)) f

/-- Setting the variables outside an embedding `e` to `0` commutes with substitution: it is
substituting into `f` the tuple `a` with those variables set to `0`. Used for `F(X, 0) = X` and
the first-order expansion of `φ(F(X, Y))` in Lemma 2.2 (`manuscript/intnorms.tex`
l.113–126). -/
theorem killCompl_subst {υ : Type*} (e : υ ↪ τ) {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (f : MvPowerSeries σ R) :
    killCompl e (subst a f) = subst (fun l => killCompl e (a l)) f := by
  have hb : HasSubst fun l => killCompl e (a l) := by
    refine ⟨fun l => ?_, fun d => ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
        coeff_zero_eq_constantCoeff_apply]
      exact ha.const_coeff l
    · simpa only [coeff_killCompl] using ha.coeff_zero (Finsupp.embDomain e d)
  ext d
  rw [coeff_killCompl, coeff_subst ha, coeff_subst hb]
  refine finsum_congr fun m => ?_
  rw [← coeff_killCompl, map_finsuppProd]
  simp only [map_pow]

/-- A series in the variables `e(i)`, for an embedding `e`, has no monomial involving a variable
outside the range of `e`. Used in Lemma 2.2 (`manuscript/intnorms.tex` l.113–126) for the
series `φ(X)` among series in `X` and `Y`. -/
theorem coeff_subst_X_embedding_eq_zero (e : σ ↪ τ) (f : MvPowerSeries σ R) {d : τ →₀ ℕ}
    {t : τ} (ht : t ∉ Set.range e) (hd : d t ≠ 0) :
    coeff d (subst (fun i => (X (e i) : MvPowerSeries τ R)) f) = 0 := by
  rw [show (fun i => (X (e i) : MvPowerSeries τ R)) = X ∘ e from rfl, ← rename_eq_subst]
  refine coeff_rename_eq_zero _ _ fun ⟨A, hA⟩ => hd ?_
  rw [← hA]
  exact Finsupp.mapDomain_of_notMem_range _ _ ht

/-- A product of powers of series without constant term has order at least its total degree.
An estimate for `MvPowerSeries.le_order_subst_sub_subst` (Lemma 2.2, `manuscript/intnorms.tex`
l.113–126). -/
theorem le_order_prod_pow {a : σ → MvPowerSeries τ R} (ha : ∀ i, 1 ≤ (a i).order)
    (e : σ →₀ ℕ) : (e.degree : ℕ∞) ≤ (e.prod fun i n => a i ^ n).order := by
  induction e using Finsupp.induction with
  | zero => simp
  | single_add i n e hi hn ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun x n => a x ^ n) (pow_zero _), map_add,
      Finsupp.degree_single]
    refine le_trans ?_ le_order_mul
    push_cast
    refine add_le_add ?_ ih
    calc (n : ℕ∞) = n • (1 : ℕ∞) := by simp
      _ ≤ n • (a i).order := nsmul_le_nsmul_right (ha i) n
      _ ≤ _ := le_order_pow n

/-- If `x ≡ y` modulo terms of degree `2` and neither has a constant term, then `x^n ≡ y^n`
modulo terms of degree `n + 1`. An estimate for `MvPowerSeries.le_order_subst_sub_subst`
(Lemma 2.2, `manuscript/intnorms.tex` l.113–126). -/
theorem le_order_pow_sub_pow {x y : MvPowerSeries τ R} (hx : 1 ≤ x.order) (hy : 1 ≤ y.order)
    (hxy : 2 ≤ (x - y).order) (n : ℕ) : (n : ℕ∞) + 1 ≤ (x ^ n - y ^ n).order := by
  induction n with
  | zero => simp [order_zero]
  | succ n ih =>
    have hyn : (n : ℕ∞) ≤ (y ^ n).order :=
      calc (n : ℕ∞) = n • (1 : ℕ∞) := by simp
        _ ≤ n • y.order := nsmul_le_nsmul_right hy n
        _ ≤ _ := le_order_pow n
    rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n by ring]
    refine le_trans (le_min ?_ ?_) min_order_le_add
    · calc ((n + 1 : ℕ) : ℕ∞) + 1 = 1 + ((n : ℕ∞) + 1) := by push_cast; ring
        _ ≤ x.order + (x ^ n - y ^ n).order := add_le_add hx ih
        _ ≤ _ := le_order_mul
    · calc ((n + 1 : ℕ) : ℕ∞) + 1 = 2 + (n : ℕ∞) := by push_cast; ring
        _ ≤ (x - y).order + (y ^ n).order := add_le_add hxy hyn
        _ ≤ _ := le_order_mul

/-- If `a_i ≡ b_i` modulo terms of degree `2` and neither has a constant term, then
`a^e ≡ b^e` modulo terms of degree `|e| + 1`. An estimate for
`MvPowerSeries.le_order_subst_sub_subst` (Lemma 2.2, `manuscript/intnorms.tex` l.113–126). -/
theorem le_order_prod_pow_sub_prod_pow {a b : σ → MvPowerSeries τ R}
    (ha : ∀ i, 1 ≤ (a i).order) (hb : ∀ i, 1 ≤ (b i).order) (hab : ∀ i, 2 ≤ (a i - b i).order)
    (e : σ →₀ ℕ) :
    (e.degree : ℕ∞) + 1 ≤ ((e.prod fun i n => a i ^ n) - e.prod fun i n => b i ^ n).order := by
  induction e using Finsupp.induction with
  | zero => simp [order_zero]
  | single_add i n e hi hn ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun x n => a x ^ n) (pow_zero _),
      Finsupp.prod_single_index (h := fun x n => b x ^ n) (pow_zero _), map_add,
      Finsupp.degree_single]
    set A := e.prod fun i n => a i ^ n
    set B := e.prod fun i n => b i ^ n
    rw [show a i ^ n * A - b i ^ n * B = a i ^ n * (A - B) + (a i ^ n - b i ^ n) * B by ring]
    have han : (n : ℕ∞) ≤ (a i ^ n).order :=
      calc (n : ℕ∞) = n • (1 : ℕ∞) := by simp
        _ ≤ n • (a i).order := nsmul_le_nsmul_right (ha i) n
        _ ≤ _ := le_order_pow n
    refine le_trans (le_min ?_ ?_) min_order_le_add
    · calc ((n + e.degree : ℕ) : ℕ∞) + 1 = n + ((e.degree : ℕ∞) + 1) := by push_cast; ring
        _ ≤ (a i ^ n).order + (A - B).order := add_le_add han ih
        _ ≤ _ := le_order_mul
    · calc ((n + e.degree : ℕ) : ℕ∞) + 1 = ((n : ℕ∞) + 1) + e.degree := by push_cast; ring
        _ ≤ (a i ^ n - b i ^ n).order + B.order :=
          add_le_add (le_order_pow_sub_pow (ha i) (hb i) (hab i) n) (le_order_prod_pow hb e)
        _ ≤ _ := le_order_mul

/-- **Substituting nearby tuples.** If `a_i ≡ b_i` modulo terms of degree `2` and neither has a
constant term, then `f(a) ≡ f(b)` modulo terms of degree `ord f + 1`: the lowest-degree part of
`f(a)` is that of `f(b)`. Used for `F(X, 0) = X` in Lemma 2.2 (`manuscript/intnorms.tex`
l.113–126). -/
theorem le_order_subst_sub_subst {a b : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (hb : HasSubst b) (ha1 : ∀ i, 1 ≤ (a i).order) (hb1 : ∀ i, 1 ≤ (b i).order)
    (hab : ∀ i, 2 ≤ (a i - b i).order) (f : MvPowerSeries σ R) :
    f.order + 1 ≤ (subst a f - subst b f).order := by
  refine le_order fun d hd => ?_
  rw [map_sub, coeff_subst ha, coeff_subst hb,
    ← finsum_sub_distrib (coeff_subst_finite ha f d) (coeff_subst_finite hb f d)]
  refine finsum_eq_zero_of_forall_eq_zero fun m => ?_
  rw [← smul_sub, ← map_sub]
  by_cases hm : coeff m f = 0
  · rw [hm, zero_smul]
  · have : coeff d ((m.prod fun s n => a s ^ n) - m.prod fun s n => b s ^ n) = 0 := by
      apply coeff_of_lt_order
      calc (d.degree : ℕ∞) < f.order + 1 := hd
        _ ≤ m.degree + 1 := by gcongr; exact order_le hm
        _ ≤ _ := le_order_prod_pow_sub_prod_pow ha1 hb1 hab m
    rw [this, smul_zero]

/-- **An idempotent substitution tangent to the identity is the identity.** If `f(f(X)) = f(X)`
and `f ≡ X` modulo terms of degree `2`, then `f = X`. This gives `F(X, 0) = X` and `F(0, Y) = Y`
for a formal group law `F` in Lemma 2.2 (`manuscript/intnorms.tex` l.113–126).

Proof: `h = f - X` satisfies `h(f(X)) = 0`, and the lowest-degree part of `h(f(X))` is that of
`h` (`MvPowerSeries.le_order_subst_sub_subst`). -/
theorem eq_X_of_subst_self [Finite σ] {f : σ → MvPowerSeries σ R}
    (hf : ∀ i, 2 ≤ (f i - X i).order) (hff : ∀ i, subst f (f i) = f i) (i : σ) : f i = X i := by
  have hX1 : ∀ i, 1 ≤ (X i : MvPowerSeries σ R).order := fun i =>
    one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X i)
  have hf1 : ∀ i, 1 ≤ (f i).order := fun i => by
    rw [show f i = (f i - X i) + X i by ring]
    exact le_trans (le_min (le_trans (by norm_num) (hf i)) (hX1 i)) min_order_le_add
  have hsub : HasSubst f := hasSubst_of_constantCoeff_zero fun i =>
    one_le_order_iff_constCoeff_eq_zero.mp (hf1 i)
  have key := le_order_subst_sub_subst hsub HasSubst.X hf1 hX1 hf (f i - X i)
  have hself : subst (fun s => (X s : MvPowerSeries σ R)) (f i - X i) = f i - X i :=
    congrFun subst_self (f i - X i)
  rw [hself, subst_sub hsub, hff, subst_X hsub, sub_self, zero_sub, order_neg] at key
  have htop : (f i - X i).order = ⊤ := by
    by_contra hne
    exact lt_irrefl _ ((ENat.add_one_le_iff hne).mp key)
  exact sub_eq_zero.mp (order_eq_top_iff.mp htop)

/-- A square matrix of power series is invertible if and only if its matrix of constant
coefficients is. For the matrix `∂F/∂Y(X, 0)` of a formal group law in Lemma 2.2
(`manuscript/intnorms.tex` l.113–133). -/
theorem isUnit_matrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPowerSeries σ R)) : IsUnit M ↔ IsUnit (M.map constantCoeff) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_constantCoeff,
    RingHom.map_det, RingHom.mapMatrix_apply]

/-- Substituting `a` into `f(X^p)` is substituting `a^p` into `f`. Used for the Frobenius twist
in Lemma 2.2 (`manuscript/intnorms.tex` l.113–126). -/
theorem subst_expand {p : ℕ} (hp : p ≠ 0) {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (f : MvPowerSeries σ R) : subst a (expand p hp f) = subst (fun i => a i ^ p) f := by
  rw [expand, substAlgHom_apply, subst_comp_subst_apply (HasSubst.X_pow hp) ha]
  congr 1
  funext i
  rw [subst_pow ha, subst_X ha]

/-- **Frobenius and substitution.** In characteristic `p`, `f(X^p)` at `a` is the `p`-expansion
of `f` at `a^(p)`, where `a^(p)` is `a` with Frobenius applied to its coefficients, because
`a_i^p = a_i^(p)(X^p)`. This is `F(X, Y)^p = F^(p)(X^p, Y^p)` for a formal group law in Lemma 2.2
(`manuscript/intnorms.tex` l.113–126). -/
theorem subst_expand_of_expChar (p : ℕ) [ExpChar R p] (hp : p ≠ 0)
    {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (f : MvPowerSeries σ R) :
    subst a (expand p hp f) = expand p hp (subst (fun i => map (frobenius R p) (a i)) f) := by
  rw [subst_expand hp ha, expand_subst p hp (ha.map _)]
  congr 1
  funext i
  rw [← map_expand, map_frobenius_expand]

end MvPowerSeries
