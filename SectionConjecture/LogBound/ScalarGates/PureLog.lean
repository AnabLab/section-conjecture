import SectionConjecture.LogBound.ScalarGates.RootSlope

/-!
# The pure logarithmic transport between algebraic centres

manuscript/trchoice.tex §23.1 item 2 and Lemma cost4 (manuscript/fxgrid.tex): in the common
rows only the pure logarithmic block is transported using the new variable `c = 1/D_k`, and
`c` is just a centre of that transport. Its frame is `F_tr(z) = z^{[T]}`
([S] l.9562–9567), its gate the Taylor gate between two algebraic centres
`α = a^N`, `β = b^N` with chosen roots `a, b` ([S] eq:energy-gate).

At the centre `a^N (1+y)` the frame is `∑_j P_j(T) a^j (1+y)^{j/N}`, the character matrix at
the unit `a (1+y)^{1/N}` (`rootSeries`). So the gate (`pureGate`) is a matrix over the
field: no pole and no slope. Its offset (`pureCost`) has the projectors, `O(D wild_v(N))`
from the binomial coefficients, and `O((1+D) N (|log‖σ a‖| + |log‖σ b‖|))` from the
centres. Summed over the places the last term is `O((1+D)(ht(a^N) + ht(b^N)))`, so
`log D_k` enters only this offset, `O((1+D)(1+log D_k))` (`rate_pureCost`), never a slope.

`stored_pureGate`: stored over every number field containing `ζ_N` and the roots.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate rate_base rate_infinity
  rate_wild rate_abs_log rate_zero)
open Equiv (Perm)
open scoped BigOperators

variable {N : ℕ} [NeZero N] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-! ### The gate -/

section Algebra

variable {K : Type} [Field K] [CharZero K]

/-- `a (1+y)^{1/N}`, the marked root of the moving coordinate at `a^N (1+y)`, as a unit. -/
def rootSeries (N : ℕ) (a : Kˣ) : (PowerSeries K)ˣ where
  val := PowerSeries.C (a : K) * PowerSeries.binomialSeries K (1 / N : ℚ)
  inv := PowerSeries.C ((a : K)⁻¹) * PowerSeries.binomialSeries K (-1 / N : ℚ)
  val_inv := by
    rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ a.ne_zero, map_one, one_mul,
      ← PowerSeries.binomialSeries_add, show (1 / N : ℚ) + -1 / N = 0 by ring,
      PowerSeries.binomialSeries_zero]
  inv_val := by
    rw [mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ a.ne_zero, map_one, one_mul,
      ← PowerSeries.binomialSeries_add, show (-1 / N : ℚ) + 1 / N = 0 by ring,
      PowerSeries.binomialSeries_zero]

omit [NeZero N] in
theorem val_rootSeries_pow (a : Kˣ) (n : ℕ) :
    ((rootSeries N a ^ n : (PowerSeries K)ˣ) : PowerSeries K) =
      PowerSeries.C ((a : K) ^ n) * PowerSeries.binomialSeries K (n / N : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih]
    change _ * (PowerSeries.C (a : K) * PowerSeries.binomialSeries K (1 / N : ℚ)) = _
    rw [mul_mul_mul_comm, ← map_mul, ← pow_succ, ← PowerSeries.binomialSeries_add]
    congr 2
    push_cast
    ring

omit [NeZero N] in
theorem val_rootSeries_inv_pow (a : Kˣ) (n : ℕ) :
    (((rootSeries N a)⁻¹ ^ n : (PowerSeries K)ˣ) : PowerSeries K) =
      PowerSeries.C ((a : K)⁻¹ ^ n) * PowerSeries.binomialSeries K (-(n : ℚ) / N) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih]
    change _ * (PowerSeries.C ((a : K)⁻¹) * PowerSeries.binomialSeries K (-1 / N : ℚ)) = _
    rw [mul_mul_mul_comm, ← map_mul, ← pow_succ, ← PowerSeries.binomialSeries_add]
    congr 2
    push_cast
    ring

/-- `F_tr` expanded at `a^N (1+y)`. -/
def pureFrameAt (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (a : Kˣ) :
    Matrix Λ Λ (PowerSeries K) :=
  charMatrix ζ T (fun _ => ((rootSeries N a : (PowerSeries K)ˣ) : PowerSeries K))

/-- `F_tr⁻¹` expanded at `a^N (1+x)`. -/
def pureFrameInvAt (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (a : Kˣ) :
    Matrix Λ Λ (PowerSeries K) :=
  charMatrix ζ T (fun _ => (((rootSeries N a)⁻¹ : (PowerSeries K)ˣ) : PowerSeries K))

/-- The pure logarithmic transport from the centre `a^N` to the centre `b^N`, with `D` modes. -/
def pureGate (D : ℕ) (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (a b : Kˣ) :
    Matrix (Λ × Fin D) (Λ × Fin D) K :=
  centreGate D (pureFrameAt ζ T b) (pureFrameInvAt ζ T a) (a ^ N) (b ^ N)

variable (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N) {T : (Unit → ZMod N) → Perm Λ}
  (hT : ∀ d d', T (d + d') = T d * T d')
include hζ hT

theorem pureGate_trans (a b c : Kˣ) :
    pureGate D ζ T b c * pureGate D ζ T a b = pureGate D ζ T a c :=
  centreGate_trans D (charMatrix_inv_mul hζ hT (fun _ => rootSeries N b)) _ _ _

theorem pureGate_inv (a b : Kˣ) : pureGate D ζ T b a * pureGate D ζ T a b = 1 :=
  centreGate_inv D (charMatrix_mul_inv hζ hT (fun _ => rootSeries N a))
    (charMatrix_inv_mul hζ hT (fun _ => rootSeries N b)) _ _

end Algebra

/-! ### Change of field -/

section Map

variable {K K' : Type} [Field K] [Field K'] [CharZero K] [CharZero K'] (φ : K →+* K')

theorem charMatrix_map_powerSeries {J : Type} [Fintype J] [DecidableEq J] {m : Type}
    [Fintype m] [DecidableEq m] (ζ : K) (P : (J → ZMod N) → Perm m) (v : J → PowerSeries K) :
    (charMatrix ζ P v).map (PowerSeries.map φ) =
      charMatrix (φ ζ) P (fun k => PowerSeries.map φ (v k)) := by
  ext x y
  simp only [charMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    map_sum, map_mul, map_prod, map_pow, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.map_C, projector_map_apply]

omit [NeZero N] in
theorem map_rootSeries (a : Kˣ) :
    PowerSeries.map φ ((rootSeries N a : (PowerSeries K)ˣ) : PowerSeries K) =
      ((rootSeries N (Units.map (φ : K →* K') a) : (PowerSeries K')ˣ) : PowerSeries K') := by
  simp only [rootSeries, map_mul, PowerSeries.map_C, map_binomialSeries, Units.coe_map,
    MonoidHom.coe_coe]

omit [NeZero N] in
theorem map_rootSeries_inv (a : Kˣ) :
    PowerSeries.map φ (((rootSeries N a)⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) =
      (((rootSeries N (Units.map (φ : K →* K') a))⁻¹ : (PowerSeries K')ˣ) : PowerSeries K') := by
  change PowerSeries.map φ (PowerSeries.C ((a : K)⁻¹) * _) =
    PowerSeries.C (((Units.map (φ : K →* K') a : K'ˣ) : K')⁻¹) * _
  simp only [map_mul, PowerSeries.map_C, map_binomialSeries, map_inv₀, Units.coe_map,
    MonoidHom.coe_coe]

theorem pureGate_map (D : ℕ) (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (a b : Kˣ) :
    (pureGate D ζ T a b).map φ =
      pureGate D (φ ζ) T (Units.map (φ : K →* K') a) (Units.map (φ : K →* K') b) := by
  rw [pureGate, pureGate, centreGate, centreGate, taylorGate_map, pureFrameAt, pureFrameAt,
    pureFrameInvAt, pureFrameInvAt, charMatrix_map_powerSeries, charMatrix_map_powerSeries]
  simp only [map_rootSeries, map_rootSeries_inv, map_sub, map_one, Units.coe_map,
    MonoidHom.coe_coe, map_mul, map_pow, map_inv₀, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val]

end Map

/-! ### Costs -/

section Costs

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {e : L → ℕ+} {v : Option Nat.Primes}
  {σ : K →+* completedAt v} {h : L → ℝ}

/-- The offset of the pure gate between the centres `a^N` and `b^N`, for `x = log‖σ a‖` and
`y = log‖σ b‖`: two character matrices (`transCost`), `4 D wild_v(N)` from the binomial
coefficients, `(2D+1) N (|x| + |y|)` from the centres and their ratio, and `O(D)` at
infinity. -/
def pureCost (v : Option Nat.Primes) (N D : ℕ) (x y : ℝ) : ℝ :=
  2 * transCost v N + 4 * D * wild v N + (2 * D + 1) * N * (|x| + |y|) +
    infinity v * (2 + D * log 2 + 7 * D)

theorem pureCost_comm (v : Option Nat.Primes) (N D : ℕ) (x y : ℝ) :
    pureCost v N D x y = pureCost v N D y x := by
  unfold pureCost
  ring

theorem transCost_nonneg (v : Option Nat.Primes) (N : ℕ) : 0 ≤ transCost v N := by
  unfold transCost
  have := projCost_nonneg v N Unit
  have := infinity_nonneg v
  have := log_natCast_nonneg N
  positivity

theorem pureCost_nonneg (v : Option Nat.Primes) (N D : ℕ) (x y : ℝ) :
    0 ≤ pureCost v N D x y := by
  unfold pureCost
  have := transCost_nonneg v N
  have := wild_nonneg v N
  have := infinity_nonneg v
  have := log_nonneg one_le_two
  positivity

omit [CharZero K] in
theorem norm_pos_units (a : Kˣ) : 0 < ‖σ (a : K)‖ :=
  norm_pos_iff.2 ((map_ne_zero σ).2 a.ne_zero)

omit [Fintype Λ] [Fintype L] [CharZero K] in
/-- The coefficients of `F_tr` at `a^N (1+y)`. -/
theorem map_coeff_charMatrix (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (w : PowerSeries K)
    (k : ℕ) :
    ((charMatrix ζ T (fun _ : Unit => w)).map
        (PowerSeries.map (HahnSeries.C : K →+* Puiseux L K))).map (PowerSeries.coeff k) =
      ∑ j : Unit → ZMod N, (HahnSeries.C : K →+* Puiseux L K) (PowerSeries.coeff k (w ^ (j ()).val)) •
        (projector ζ T j).map (HahnSeries.C : K →+* Puiseux L K) := by
  refine Matrix.ext fun x y => ?_
  simp only [charMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.prod_unique, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, map_sum, map_mul, PowerSeries.map_C, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_map]

/-- A character matrix of one power series, coefficient by coefficient. -/
theorem quote_coeff_charMatrix {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    (T : (Unit → ZMod N) → Perm Λ) {w : PowerSeries K} {k : ℕ} {c : ℝ}
    (hw : ∀ n < N, ‖σ (PowerSeries.coeff k (w ^ n))‖ ≤ exp c) :
    Quote e v σ h 0 (c + transCost v N)
      (((charMatrix ζ T (fun _ : Unit => w)).map
        (PowerSeries.map (HahnSeries.C : K →+* Puiseux L K))).map (PowerSeries.coeff k)) := by
  rw [map_coeff_charMatrix]
  refine quote_sum (p := fun _ => c + projCost v N Unit) (fun j _ => ?_) (fun hv => ?_)
    (fun hv j _ => ?_)
  · simpa using (bill_C (e := e) (h := h) (hw _ (ZMod.val_lt (j ())))).smul
      (quote_projector σ hζ T j)
  · subst v
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, transCost, infinity_none, one_mul,
      ← add_assoc, exp_add (c + _), mul_comm]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (exp_pos _).le
    rw [Fintype.card_fun, ZMod.card, Fintype.card_unit, pow_one,
      exp_log (by exact_mod_cast NeZero.pos N)]
  · simp [transCost, infinity, hv]

/-- `‖b^n binom(n/N, k)‖ ≤ exp(N |log‖b‖| + 1_∞ + 2 D wild_v(N))` for `n < N`, `k ≤ D`. -/
theorem norm_coeff_rootSeries_pow (a : Kˣ) {n k D : ℕ} (hn : n < N) (hk : k ≤ D) :
    ‖σ (PowerSeries.coeff k ((rootSeries N a : PowerSeries K) ^ n))‖ ≤
      exp (N * |log ‖σ (a : K)‖| + infinity v + 2 * D * wild v N) := by
  rw [← Units.val_pow_eq_pow_val, val_rootSeries_pow, PowerSeries.coeff_C_mul,
    PowerSeries.binomialSeries_coeff, Rat.smul_one_eq_cast, map_mul, map_pow, map_ratCast,
    norm_mul, norm_pow]
  have hc := choose_bound v N (n : ℤ) k
  simp only [Int.cast_natCast, Nat.abs_cast] at hc
  rw [← exp_log (norm_pos_units (σ := σ) a), ← exp_nat_mul, exp_log (norm_pos_units a)]
  refine (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn.le
  have h1 : (n : ℝ) * log ‖σ (a : K)‖ ≤ N * |log ‖σ (a : K)‖| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hnN (abs_nonneg _))
  have h2 : infinity v * n / N ≤ infinity v := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (infinity_nonneg v) ((div_le_one hN).2 hnN)
  have h3 : 2 * wild v N * k ≤ 2 * D * wild v N := by
    have := wild_nonneg v N
    have : (k : ℝ) ≤ D := by exact_mod_cast hk
    nlinarith
  linarith

/-- The same for the inverse frame, with `a⁻¹` and `binom(-n/N, k)`. -/
theorem norm_coeff_rootSeries_inv_pow (a : Kˣ) {n k D : ℕ} (hn : n < N) (hk : k ≤ D) :
    ‖σ (PowerSeries.coeff k ((((rootSeries N a)⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) ^ n))‖ ≤
      exp (N * |log ‖σ (a : K)‖| + infinity v + 2 * D * wild v N) := by
  rw [← Units.val_pow_eq_pow_val, val_rootSeries_inv_pow, PowerSeries.coeff_C_mul,
    PowerSeries.binomialSeries_coeff, Rat.smul_one_eq_cast, map_mul, map_pow, map_inv₀,
    map_ratCast, norm_mul, norm_pow, norm_inv]
  have hc := choose_bound v N (-(n : ℤ)) k
  simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] at hc
  rw [← exp_log (norm_pos_units (σ := σ) a), ← exp_neg, ← exp_nat_mul,
    exp_log (norm_pos_units a)]
  refine (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn.le
  have h1 : (n : ℝ) * -log ‖σ (a : K)‖ ≤ N * |log ‖σ (a : K)‖| :=
    (mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hnN (abs_nonneg _))
  have h2 : infinity v * n / N ≤ infinity v := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (infinity_nonneg v) ((div_le_one hN).2 hnN)
  have h3 : 2 * wild v N * k ≤ 2 * D * wild v N := by
    have := wild_nonneg v N
    have : (k : ℝ) ≤ D := by exact_mod_cast hk
    nlinarith
  linarith

omit [NeZero N] [CharZero K] in
/-- The ratio of the centres: `‖b^N / a^N‖ ≤ exp(N (|log‖a‖| + |log‖b‖|))`. -/
theorem norm_centre_ratio_le (a b : Kˣ) :
    ‖σ ((b ^ N * (a ^ N)⁻¹ : Kˣ) : K)‖ ≤
      exp (N * (|log ‖σ (a : K)‖| + |log ‖σ (b : K)‖|)) := by
  have ha := norm_pos_units (σ := σ) a
  have hb := norm_pos_units (σ := σ) b
  rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, map_mul, map_inv₀, map_pow, map_pow, norm_mul, norm_inv,
    norm_pow, norm_pow]
  have key : ‖σ (b : K)‖ ^ N * (‖σ (a : K)‖ ^ N)⁻¹ =
      exp (N * log ‖σ (b : K)‖ - N * log ‖σ (a : K)‖) := by
    rw [exp_sub, ← log_pow, ← log_pow, exp_log (pow_pos hb N), exp_log (pow_pos ha N),
      div_eq_mul_inv]
  rw [key, ← mul_sub]
  refine exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  linarith [le_abs_self (log ‖σ (b : K)‖), neg_abs_le (log ‖σ (a : K)‖)]

/-- **The cost of the pure gate.** No pole and no slope: the gate is a matrix over the field,
and the centres enter only the offset `pureCost`. -/
theorem quote_pureGate {ζ : K} (hζ : IsPrimitiveRoot ζ N) (T : (Unit → ZMod N) → Perm Λ)
    (D : ℕ) (a b : Kˣ) :
    Quote e v σ h 0 (pureCost v N D (log ‖σ (a : K)‖) (log ‖σ (b : K)‖))
      ((pureGate D ζ T a b).map (HahnSeries.C : K →+* Puiseux L K)) := by
  set x := log ‖σ (a : K)‖
  set y := log ‖σ (b : K)‖
  set r : Kˣ := b ^ N * (a ^ N)⁻¹
  have hr : ‖σ (r : K)‖ ≤ exp (N * (|x| + |y|)) := norm_centre_ratio_le a b
  have hc : 0 ≤ (N : ℝ) * (|x| + |y|) := by positivity
  have Hs : Bill e v σ h 0 (N * (|x| + |y|)) (HahnSeries.C (r : K)) := bill_C hr
  have Hγ : Bill e v σ h 0 (N * (|x| + |y|) + infinity v * log 2)
      (HahnSeries.C ((r : K) - 1)) := by
    rw [map_sub, map_one, sub_eq_add_neg]
    refine Hs.add bill_one.neg (fun hv => ?_) (fun hv => ?_)
    · subst v
      rw [infinity_none, one_mul, exp_add, exp_log two_pos, exp_zero, mul_two]
      linarith [one_le_exp hc]
    · simp [infinity, hv, hc]
  have hD : ∀ {c : ℝ} {g : Puiseux L K}, 0 ≤ c → Bill e v σ h 0 c g →
      ∀ k < D, Bill e v σ h 0 (D * c) (g ^ k) := by
    intro c g hc0 H k hk
    have := H.pow k
    rw [smul_zero] at this
    exact this.mono_b (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hc0)
  have HΦ : ∀ k < D, Quote e v σ h 0 ((N * |y| + infinity v + 2 * D * wild v N) + transCost v N)
      (((pureFrameAt ζ T b).map (PowerSeries.map (HahnSeries.C : K →+* Puiseux L K))).map
        (PowerSeries.coeff k)) := fun k hk =>
    quote_coeff_charMatrix hζ T fun n hn => norm_coeff_rootSeries_pow b hn hk.le
  have HΨ : ∀ k < D, Quote e v σ h 0 ((N * |x| + infinity v + 2 * D * wild v N) + transCost v N)
      (((pureFrameInvAt ζ T a).map (PowerSeries.map (HahnSeries.C : K →+* Puiseux L K))).map
        (PowerSeries.coeff k)) := fun k hk =>
    quote_coeff_charMatrix hζ T fun n hn => norm_coeff_rootSeries_inv_pow a hn hk.le
  have H := quote_taylorGate HΦ HΨ
    (hD (add_nonneg hc (mul_nonneg (infinity_nonneg v) (log_nonneg one_le_two))) Hγ) (hD hc Hs)
  rw [pureGate, centreGate, taylorGate_map]
  simp only [add_zero] at H
  refine H.mono_b (le_of_eq ?_)
  unfold pureCost
  ring

end Costs

/-! ### Stored -/

section Stored

variable {L : Type} [Fintype L]

/-- The pure gate from `a^N` to `b^N` and the gate back, as a unit over `Puiseux L K`. -/
def pureUnit (L : Type) {K : Type} [Field K] [CharZero K] (D : ℕ) {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) {T : (Unit → ZMod N) → Perm Λ}
    (hT : ∀ d d', T (d + d') = T d * T d') (a b : Kˣ) :
    (Matrix (Λ × Fin D) (Λ × Fin D) (Puiseux L K))ˣ where
  val := (pureGate D ζ T a b).map HahnSeries.C
  inv := (pureGate D ζ T b a).map HahnSeries.C
  val_inv := by
    rw [← Matrix.map_mul, pureGate_inv D hζ hT b a, Matrix.map_one _ (map_zero _) (map_one _)]
  inv_val := by
    rw [← Matrix.map_mul, pureGate_inv D hζ hT a b, Matrix.map_one _ (map_zero _) (map_one _)]

omit [Fintype L] in
theorem upU_pureUnit {K K' : Type} [Field K] [Field K'] [CharZero K] [CharZero K']
    (φ : K →+* K') (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N) {T : (Unit → ZMod N) → Perm Λ}
    (hT : ∀ d d', T (d + d') = T d * T d') (a b : Kˣ) :
    upU φ (pureUnit L D hζ hT a b) =
      pureUnit L D (hζ.map_of_injective φ.injective) hT (Units.map (φ : K →* K') a)
        (Units.map (φ : K →* K') b) := by
  refine Units.ext ?_
  rw [upU_val]
  change ((pureGate D ζ T a b).map HahnSeries.C).map (up φ) =
    (pureGate D (φ ζ) T _ _).map HahnSeries.C
  rw [← pureGate_map, Matrix.map_map, Matrix.map_map]
  congr 1
  funext x
  exact up_C φ x

omit [NeZero N] in
/-- The offsets of the pure gate are summable over the places. The centres contribute
`(2D+1) N · 2 (ht(a) + ht(b))`, that is `O((1+D)(ht(a^N) + ht(b^N)))`: for the centre
`c = 1/D_k` this is where `log D_k` enters, and only here. -/
theorem rate_pureCost (K : Type) [Field K] [NumberField K] (D : ℕ) (a b : Kˣ) :
    Rate K (fun v σ => pureCost v N D (log ‖σ (a : K)‖) (log ‖σ (b : K)‖))
      ((2 + 4 * D) * (1 + log N) + (2 * D + 1) * N * (2 * height (a : K) + 2 * height (b : K)) +
        (2 * log N + 2 + D * log 2 + 7 * D) * 1) := by
  have hC : 0 ≤ 2 * log N + 2 + D * log 2 + 7 * D := by
    have := log_natCast_nonneg N
    have := log_nonneg one_le_two
    positivity
  refine Rate.weaken ((((rate_wild K N).scale (by positivity : (0 : ℝ) ≤ 2 + 4 * D)).add
    (((rate_abs_log (a : K)).add (rate_abs_log (b : K))).scale
      (by positivity : (0 : ℝ) ≤ (2 * D + 1) * N))).add ((rate_infinity K).scale hC))
    (fun v σ => pureCost_nonneg ..) (fun v σ => ?_)
  have hp : projCost v N Unit ≤ wild v N := by
    unfold projCost
    split
    · exact wild_nonneg v N
    · simp
  unfold pureCost transCost
  nlinarith [infinity_nonneg v]

/-- The budget of the pure gate: no pole, no slope, the offset `pureCost`. -/
def pureBudget (K : Type) [Field K] [NumberField K] (e : L → ℕ+) (N D : ℕ) [NeZero N]
    (a b : Kˣ) : GrowthBudget K e where
  m := 0
  b v σ := pureCost v N D (log ‖σ (a : K)‖) (log ‖σ (b : K)‖)
  h _ _ := 0
  m_nonneg := le_rfl
  b_nonneg v σ := pureCost_nonneg ..
  h_nonneg _ _ := le_rfl
  b_summable := (rate_pureCost (N := N) K D a b).summable
  h_summable _ := by simp

variable {K : Type} [Field K] [NumberField K] (φ : K →+* qbar) (e : L → ℕ+) (D : ℕ) {ζ : K}
  (hζ : IsPrimitiveRoot ζ N) {T : (Unit → ZMod N) → Perm Λ}
  (hT : ∀ d d', T (d + d') = T d * T d')

/-- **The pure gate is stored over `K`.** For a number field `K` containing `ζ_N` and the
roots `a, b` of the centres, the pure gate over `qbar` of the data carried along `φ` is stored
over `K`, with no pole, no slope and the offset `pureCost`. -/
theorem stored_pureGate (a b : Kˣ) :
    FullRows.Stored φ (pureBudget K e N D a b)
      (pureUnit L D (hζ.map_of_injective φ.injective) hT (Units.map (φ : K →* qbar) a)
        (Units.map (φ : K →* qbar) b)) := by
  rw [← upU_pureUnit φ D hζ hT a b]
  refine FullRows.Stored.of_carries ⟨?_, ?_⟩
  · have Q : ∀ v (σ : K →+* completedAt v), Quote e v σ 0 0
        (pureCost v N D (log ‖σ (a : K)‖) (log ‖σ (b : K)‖))
        ((pureGate D ζ T a b).map HahnSeries.C) := fun v σ => quote_pureGate hζ T D a b
    exact ⟨(Q none (qbar.subtype.comp φ)).pole, fun v σ => (Q v σ).bulk⟩
  · have Q : ∀ v (σ : K →+* completedAt v), Quote e v σ 0 0
        (pureCost v N D (log ‖σ (a : K)‖) (log ‖σ (b : K)‖))
        ((pureGate D ζ T b a).map HahnSeries.C) := fun v σ =>
      (quote_pureGate hζ T D b a).mono_b (le_of_eq (pureCost_comm ..))
    exact ⟨(Q none (qbar.subtype.comp φ)).pole, fun v σ => (Q v σ).bulk⟩

end Stored

end

end SectionConjecture.LogBound.ScalarGates
