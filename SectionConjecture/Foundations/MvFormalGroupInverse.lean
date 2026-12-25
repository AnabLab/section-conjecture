import SectionConjecture.Foundations.MvFormalGroup

/-!
# The formal inverse of a formal group law

A formal group law `F` in `g` variables has a formal inverse `ι(X)`, with `F(X, ι(X)) = 0`
(`MvFormalGroup.exists_inverse`). The proof of `eq:multival` in Lemma 2.2 (`intnorms.tex`,
lines 134–140) uses it for the formal group difference `H -_F H' = F(H, ι(H'))` of two tuples of
power series.

`ι` is the limit of the successive approximations `y₀ = 0`, `y_{n+1} = y_n - F(X, y_n)`. Since
`F(X, Y) = X + Y + Q(X, Y)` with `Q` of order at least `2`, the step
`y ↦ y - F(X, y) = -X - Q(X, y)` raises the order of differences by one
(`MvPowerSeries.order_add_le_order_subst_sub_subst`).
-/

noncomputable section

namespace MvPowerSeries

variable {σ τ R : Type*} [CommRing R]

/-- If `x ≡ y` modulo terms of degree `m + 1` and neither has a constant term, then `x^n ≡ y^n`
modulo terms of degree `n + m`. -/
theorem natCast_add_le_order_pow_sub_pow {x y : MvPowerSeries τ R} (hx : 1 ≤ x.order)
    (hy : 1 ≤ y.order) {m : ℕ} (hxy : (m : ℕ∞) + 1 ≤ (x - y).order) (n : ℕ) :
    (n : ℕ∞) + m ≤ (x ^ n - y ^ n).order := by
  induction n with
  | zero => simp [order_zero]
  | succ n ih =>
    have hyn : (n : ℕ∞) ≤ (y ^ n).order :=
      calc (n : ℕ∞) = n • (1 : ℕ∞) := by simp
        _ ≤ n • y.order := nsmul_le_nsmul_right hy n
        _ ≤ _ := le_order_pow n
    rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n by ring]
    refine le_trans (le_min ?_ ?_) min_order_le_add
    · calc ((n + 1 : ℕ) : ℕ∞) + m = 1 + ((n : ℕ∞) + m) := by push_cast; ring
        _ ≤ x.order + (x ^ n - y ^ n).order := add_le_add hx ih
        _ ≤ _ := le_order_mul
    · calc ((n + 1 : ℕ) : ℕ∞) + m = ((m : ℕ∞) + 1) + n := by push_cast; ring
        _ ≤ (x - y).order + (y ^ n).order := add_le_add hxy hyn
        _ ≤ _ := le_order_mul

/-- If `a_i ≡ b_i` modulo terms of degree `m + 1` and neither has a constant term, then
`a^e ≡ b^e` modulo terms of degree `|e| + m`. -/
theorem degree_add_le_order_prod_pow_sub_prod_pow {a b : σ → MvPowerSeries τ R}
    (ha : ∀ i, 1 ≤ (a i).order) (hb : ∀ i, 1 ≤ (b i).order) {m : ℕ}
    (hab : ∀ i, (m : ℕ∞) + 1 ≤ (a i - b i).order) (e : σ →₀ ℕ) :
    (e.degree : ℕ∞) + m ≤ ((e.prod fun i n => a i ^ n) - e.prod fun i n => b i ^ n).order := by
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
    · calc ((n + e.degree : ℕ) : ℕ∞) + m = n + ((e.degree : ℕ∞) + m) := by push_cast; ring
        _ ≤ (a i ^ n).order + (A - B).order := add_le_add han ih
        _ ≤ _ := le_order_mul
    · calc ((n + e.degree : ℕ) : ℕ∞) + m = ((n : ℕ∞) + m) + e.degree := by push_cast; ring
        _ ≤ (a i ^ n - b i ^ n).order + B.order :=
          add_le_add (natCast_add_le_order_pow_sub_pow (ha i) (hb i) (hab i) n)
            (le_order_prod_pow hb e)
        _ ≤ _ := le_order_mul

/-- **Substituting nearby tuples.** If `a_i ≡ b_i` modulo terms of degree `m + 1` and neither has
a constant term, then `f(a) ≡ f(b)` modulo terms of degree `ord f + m`. -/
theorem order_add_le_order_subst_sub_subst {a b : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (hb : HasSubst b) (ha₁ : ∀ i, 1 ≤ (a i).order) (hb₁ : ∀ i, 1 ≤ (b i).order) {m : ℕ}
    (hab : ∀ i, (m : ℕ∞) + 1 ≤ (a i - b i).order) (f : MvPowerSeries σ R) :
    f.order + m ≤ (subst a f - subst b f).order := by
  refine le_order fun d hd => ?_
  rw [map_sub, coeff_subst ha, coeff_subst hb,
    ← finsum_sub_distrib (coeff_subst_finite ha f d) (coeff_subst_finite hb f d)]
  refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
  rw [← smul_sub, ← map_sub]
  by_cases he : coeff e f = 0
  · rw [he, zero_smul]
  · have : coeff d ((e.prod fun s n => a s ^ n) - e.prod fun s n => b s ^ n) = 0 := by
      apply coeff_of_lt_order
      calc (d.degree : ℕ∞) < f.order + m := hd
        _ ≤ e.degree + m := by gcongr; exact order_le he
        _ ≤ _ := degree_add_le_order_prod_pow_sub_prod_pow ha₁ hb₁ hab e
    rw [this, smul_zero]

end MvPowerSeries

namespace SectionConjecture.MvFormalGroup

open MvPowerSeries

variable {R : Type*} [CommRing R] {g : ℕ} (F : MvFormalGroup R g)

/-- The part `F(X, Y) - X - Y` of a formal group law has order at least `2`. -/
theorem two_le_order_law_sub (j : Fin g) :
    2 ≤ (F.law j - X ((0 : Fin 2), j) - X ((1 : Fin 2), j)).order := by
  refine le_order fun d hd => ?_
  have hd₂ : d.degree ≤ 1 := by
    have : (d.degree : ℕ∞) < 2 := hd
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  rcases hd₂.eq_or_lt with h₁ | h₁
  · obtain ⟨⟨a, i⟩, rfl⟩ : d ∈ Set.range fun x => Finsupp.single x 1 := by
      rw [Finsupp.range_single_one]
      exact h₁
    rw [map_sub, map_sub, F.coeff_law_single, coeff_X, coeff_X]
    fin_cases a <;> by_cases hij : i = j <;>
      simp [hij, Finsupp.single_left_inj one_ne_zero]
  · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    simp [F.constantCoeff_law]

/-- One step `y ↦ y - F(X, y)` of the successive approximation of the formal inverse. -/
def invStep (y : Fin g → MvPowerSeries (Fin g) R) : Fin g → MvPowerSeries (Fin g) R :=
  fun j => y j - subst₂ (F.law j) (fun i => X i) y

/-- The approximation step keeps tuples without constant term without constant term. -/
theorem constantCoeff_invStep {y : Fin g → MvPowerSeries (Fin g) R}
    (hy : ∀ i, constantCoeff (y i) = 0) (j : Fin g) : constantCoeff (F.invStep y j) = 0 := by
  rw [invStep, map_sub, hy, constantCoeff_subst₂ (F.constantCoeff_law j) constantCoeff_X hy,
    sub_zero]

/-- **The approximation step is a contraction**: if `y ≡ y'` modulo terms of degree `m + 1`,
then `y - F(X, y) ≡ y' - F(X, y')` modulo terms of degree `m + 2`. -/
theorem natCast_add_two_le_order_invStep_sub {y y' : Fin g → MvPowerSeries (Fin g) R}
    (hy : ∀ i, constantCoeff (y i) = 0) (hy' : ∀ i, constantCoeff (y' i) = 0) {m : ℕ}
    (hyy' : ∀ i, (m : ℕ∞) + 1 ≤ (y i - y' i).order) (j : Fin g) :
    (m : ℕ∞) + 2 ≤ (F.invStep y j - F.invStep y' j).order := by
  have hX : ∀ i : Fin g, constantCoeff (X (R := R) i) = 0 := fun i => constantCoeff_X i
  set c : Fin 2 × Fin g → MvPowerSeries (Fin g) R :=
    fun x => ![fun i => X (R := R) i, y] x.1 x.2 with hc_def
  set c' : Fin 2 × Fin g → MvPowerSeries (Fin g) R :=
    fun x => ![fun i => X (R := R) i, y'] x.1 x.2 with hc'_def
  have hc : HasSubst c := hasSubst_pair hX hy
  have hc' : HasSubst c' := hasSubst_pair hX hy'
  set Q := F.law j - X ((0 : Fin 2), j) - X ((1 : Fin 2), j) with hQ_def
  have hQ : F.law j = Q + X ((0 : Fin 2), j) + X ((1 : Fin 2), j) := by
    rw [hQ_def]
    ring
  have key : F.invStep y j - F.invStep y' j = -(subst c Q - subst c' Q) := by
    simp only [invStep, subst₂]
    rw [hQ, subst_add hc, subst_add hc, subst_add hc', subst_add hc', subst_X hc, subst_X hc,
      subst_X hc', subst_X hc']
    simp only [hc_def, hc'_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h₁ : ∀ (z : Fin g → MvPowerSeries (Fin g) R), (∀ i, constantCoeff (z i) = 0) →
      ∀ x : Fin 2 × Fin g, 1 ≤ (![fun i => X (R := R) i, z] x.1 x.2).order := by
    rintro z hz ⟨a, i⟩
    fin_cases a
    · exact one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X i)
    · exact one_le_order_iff_constCoeff_eq_zero.mpr (hz i)
  have hcc' : ∀ x, (m : ℕ∞) + 1 ≤ (c x - c' x).order := by
    rintro ⟨a, i⟩
    fin_cases a
    · simp [hc_def, hc'_def, order_zero]
    · exact hyy' i
  rw [key, order_neg]
  calc (m : ℕ∞) + 2 = 2 + m := add_comm _ _
    _ ≤ Q.order + m := by gcongr; exact F.two_le_order_law_sub j
    _ ≤ _ := order_add_le_order_subst_sub_subst hc hc' (h₁ y hy) (h₁ y' hy') hcc' Q

/-- The successive approximations `y₀ = 0`, `y_{n+1} = y_n - F(X, y_n)` of the formal inverse. -/
def invApprox : ℕ → Fin g → MvPowerSeries (Fin g) R
  | 0 => 0
  | n + 1 => F.invStep (invApprox n)

/-- The approximations of the formal inverse have no constant term. -/
theorem constantCoeff_invApprox (n : ℕ) (i : Fin g) : constantCoeff (F.invApprox n i) = 0 := by
  induction n generalizing i with
  | zero => exact map_zero _
  | succ n ih => exact F.constantCoeff_invStep ih i

/-- Consecutive approximations agree modulo terms of degree `n + 1`. -/
theorem natCast_add_one_le_order_invApprox_succ_sub (n : ℕ) (i : Fin g) :
    (n : ℕ∞) + 1 ≤ (F.invApprox (n + 1) i - F.invApprox n i).order := by
  induction n generalizing i with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_le_order_iff_constCoeff_eq_zero, map_sub,
      F.constantCoeff_invApprox, F.constantCoeff_invApprox, sub_zero]
  | succ n ih =>
    have h := F.natCast_add_two_le_order_invStep_sub (F.constantCoeff_invApprox (n + 1))
      (F.constantCoeff_invApprox n) ih i
    rw [show ((n + 1 : ℕ) : ℕ∞) + 1 = (n : ℕ∞) + 2 by push_cast; ring]
    exact h

/-- The coefficients of degree at most `n` of the approximations are stable from `y_n` on. -/
theorem coeff_invApprox_of_le {n n' : ℕ} (h : n ≤ n') (i : Fin g) {d : Fin g →₀ ℕ}
    (hd : d.degree ≤ n) : coeff d (F.invApprox n' i) = coeff d (F.invApprox n i) := by
  induction n', h using Nat.le_induction with
  | base => rfl
  | succ n' hn' ih =>
    rw [← ih, ← sub_eq_zero, ← map_sub]
    apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ (F.natCast_add_one_le_order_invApprox_succ_sub n' i)
    exact_mod_cast Nat.lt_succ_of_le (hd.trans hn')

/-- **The formal inverse.** A formal group law `F` in `g` variables over a commutative ring `R`
has a formal inverse: a `g`-tuple `ι(X)` of power series over `R` without constant term with
`F(X, ι(X)) = 0`. It is the limit of the successive approximations `y₀ = 0`,
`y_{n+1} = y_n - F(X, y_n)`, which agree modulo terms of degree `n + 1`
(`MvFormalGroup.natCast_add_one_le_order_invApprox_succ_sub`). -/
theorem exists_inverse :
    ∃ ι : Fin g → MvPowerSeries (Fin g) R, (∀ j, constantCoeff (ι j) = 0) ∧
      ∀ j, subst₂ (F.law j) (fun i => X (R := R) i) ι = 0 := by
  -- the limit `ι` of the approximations: its coefficient of degree `n` is that of `y_n`
  let ι : Fin g → MvPowerSeries (Fin g) R := fun i d => coeff d (F.invApprox d.degree i)
  have hι : ∀ (n : ℕ) i, (n : ℕ∞) + 1 ≤ (ι i - F.invApprox n i).order := fun n i =>
    le_order fun d hd => by
      have hdn : d.degree ≤ n := by
        have : (d.degree : ℕ∞) < n + 1 := hd
        exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
      rw [map_sub, sub_eq_zero]
      exact (F.coeff_invApprox_of_le hdn i le_rfl).symm
  have hι₀ : ∀ i, constantCoeff (ι i) = 0 := fun i => by
    have h := hι 0 i
    rw [Nat.cast_zero, zero_add, one_le_order_iff_constCoeff_eq_zero, map_sub,
      F.constantCoeff_invApprox, sub_zero] at h
    exact h
  refine ⟨ι, hι₀, fun j => ?_⟩
  -- `ι` is a fixed point of the approximation step
  have hfix : F.invStep ι j - ι j = 0 := by
    rw [← order_eq_top_iff, ENat.eq_top_iff_forall_ge]
    intro n
    have h₁ := F.natCast_add_two_le_order_invStep_sub hι₀ (F.constantCoeff_invApprox n)
      (hι n) j
    have h₂ : ((n + 1 : ℕ) : ℕ∞) + 1 ≤ (ι j - F.invStep (F.invApprox n) j).order := hι (n + 1) j
    rw [show F.invStep ι j - ι j = (F.invStep ι j - F.invStep (F.invApprox n) j) +
      -(ι j - F.invStep (F.invApprox n) j) by ring]
    refine le_trans (le_min ?_ ?_) min_order_le_add
    · exact le_trans le_self_add h₁
    · rw [order_neg]
      refine le_trans ?_ h₂
      exact le_trans (by simp) le_self_add
  simpa only [invStep, sub_sub_cancel_left, neg_eq_zero] using hfix

end SectionConjecture.MvFormalGroup
