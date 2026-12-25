import SectionConjecture.LogBound.ScalarGates.Ramp

/-!
# The Taylor gate of the ramp frame between two endpoint variables

[S] (`main.tex`, eq:energy-gate, l.9244–9267) for the frame `F = (∏_m W_m) F_tr` of
`Ramp.lean`. An endpoint is a variable `a` of `L` (for instance the deep ramp `u₀` or the
ramp `u`) together with the marked roots of the monomials there and the marked root
`X_a^{k/e_a}` of the moving coordinate (`Endpoint`). The gate (`rampGate`) is the
`centreGate` with centres `X_a`, `X_b`, the expansion of `F` at `X_b (1+y)` and that of
`F⁻¹` at `X_a (1+x)` (openai/math `slide`).

* `rampGate_trans`: `T_{bc} T_{ab} = T_{ac}`, so the gate back is the inverse
  (`rampGate_inv`).
* `quote_rampGate`: at every place, slopes increased by `1` at infinity in the two
  endpoint variables, a pole of order `N k_a + 2 D e_a` in `a` only, and offset
  `2 rampCost + 2D (wild_v(e_a) + wild_v(e_b)) + O(D + N k_a / e_a)` at infinity
  (`rampGateCost`). Summed over places, the `wild` terms give `O(D (1 + log e))`.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open Equiv (Perm)

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {N : ℕ} [NeZero N]
  {Λ A : Type} [Fintype Λ] [DecidableEq Λ] [Fintype A] [DecidableEq A]

/-- An endpoint of a ramp transport: the variable, the marked roots `m^{1/N}` of the
monomials there, and the exponent `k` of the marked root `X^{k/e}` of the moving
coordinate. -/
structure Endpoint (L K A : Type) [Fintype L] [Field K] where
  var : L
  root : A → Puiseux L K
  k : ℤ

/-- The expansion of the frame at `X_q (1+y)`. -/
def frameAt (e : L → ℕ+) (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
    (T : (Unit → ZMod N) → Perm Λ) (q : Endpoint L K A) :
    Matrix Λ Λ (PowerSeries (Puiseux L K)) :=
  (rampFrame ζ P T q.root q.var q.k).map (slide (e q.var : ℕ) q.var)

/-- The expansion of the inverse frame at `X_q (1+x)`. -/
def frameInvAt (e : L → ℕ+) (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
    (T : (Unit → ZMod N) → Perm Λ) (q : Endpoint L K A) :
    Matrix Λ Λ (PowerSeries (Puiseux L K)) :=
  (rampFrameInv ζ P T q.root q.var q.k).map (slide (e q.var : ℕ) q.var)

/-- The endpoint variable `X_q` as a unit. -/
def centre (e : L → ℕ+) (q : Endpoint L K A) : (Puiseux L K)ˣ :=
  monomial (Pi.single q.var (e q.var : ℤ))

/-- The Taylor gate `T_{pq} = U_q U_p⁻¹` of the ramp frame, with `D` modes. -/
def rampGate (e : L → ℕ+) (D : ℕ) (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
    (T : (Unit → ZMod N) → Perm Λ) (p q : Endpoint L K A) :
    Matrix (Λ × Fin D) (Λ × Fin D) (Puiseux L K) :=
  centreGate D (frameAt e ζ P T q) (frameInvAt e ζ P T p) (centre e p) (centre e q)

section Algebra

variable (e : L → ℕ+) (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
  {P : (A × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
  {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d')
include hζ hP hT

theorem frameInvAt_mul_frameAt (q : Endpoint L K A) :
    frameInvAt e ζ P T q * frameAt e ζ P T q = 1 := by
  change (slide (e q.var : ℕ) q.var).mapMatrix _ * (slide (e q.var : ℕ) q.var).mapMatrix _ = 1
  rw [← map_mul, rampFrameInv_mul hζ hP hT, map_one]

theorem frameAt_mul_frameInvAt (q : Endpoint L K A) :
    frameAt e ζ P T q * frameInvAt e ζ P T q = 1 := by
  change (slide (e q.var : ℕ) q.var).mapMatrix _ * (slide (e q.var : ℕ) q.var).mapMatrix _ = 1
  rw [← map_mul, rampFrame_mul_inv hζ hP hT, map_one]

/-- `T_{qr} T_{pq} = T_{pr}`. -/
theorem rampGate_trans (p q r : Endpoint L K A) :
    rampGate e D ζ P T q r * rampGate e D ζ P T p q = rampGate e D ζ P T p r :=
  centreGate_trans D (frameInvAt_mul_frameAt e hζ hP hT q) _ _ _

/-- The gate back is the inverse. -/
theorem rampGate_inv (p q : Endpoint L K A) :
    rampGate e D ζ P T q p * rampGate e D ζ P T p q = 1 :=
  centreGate_inv D (frameAt_mul_frameInvAt e hζ hP hT p) (frameInvAt_mul_frameAt e hζ hP hT q)
    _ _

end Algebra

/-! ### Cost -/

variable {e : L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : L → ℝ}

omit [CharZero K] [Fintype A] [DecidableEq A] in
/-- The ratio of the centres. -/
theorem centre_ratio (p q : Endpoint L K A) :
    ((centre e q * (centre e p)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) =
      ((monomial (Pi.single q.var (e q.var : ℤ) - Pi.single p.var (e p.var : ℤ)) :
        (Puiseux L K)ˣ) : Puiseux L K) := by
  rw [centre, centre, monomial_inv, monomial_mul, sub_eq_add_neg]

omit [CharZero K] in
/-- Powers of `X_b / X_a`, `k ≤ D`, with a pole of order `D e_a` in `a`. -/
theorem bill_ratio_pow {a b : L} (hab : a ≠ b) {D k : ℕ} (hk : k ≤ D) (hh : 0 ≤ h) :
    Bill e v σ h (Pi.single a (D * (e a : ℤ))) 0
      (((monomial (Pi.single b (e b : ℤ) - Pi.single a (e a : ℤ)) : (Puiseux L K)ˣ) :
        Puiseux L K) ^ k) := by
  rw [← Units.val_pow_eq_pow_val, val_monomial_pow]
  refine bill_monomial (fun j => ?_) hh
  rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, nsmul_eq_mul]
  have hk' : (k : ℤ) ≤ D := by exact_mod_cast hk
  by_cases hja : j = a
  · subst hja
    rw [Pi.single_eq_of_ne hab, Pi.single_eq_same, Pi.single_eq_same]
    have : (0 : ℤ) < (e j : ℤ) := by exact_mod_cast (e j).pos
    nlinarith
  · rw [Pi.single_eq_of_ne hja, Pi.single_eq_of_ne hja, sub_zero, add_zero]
    by_cases hjb : j = b
    · subst hjb
      rw [Pi.single_eq_same]
      positivity
    · rw [Pi.single_eq_of_ne hjb, mul_zero]

omit [CharZero K] in
/-- Powers of `X_b / X_a − 1`, `k ≤ D`: pole `D e_a` in `a`, offset `D log 2` at
infinity. -/
theorem bill_ratio_sub_one_pow {a b : L} (hab : a ≠ b) {D k : ℕ} (hk : k ≤ D) (hh : 0 ≤ h) :
    Bill e v σ h (Pi.single a (D * (e a : ℤ))) (D * (infinity v * log 2))
      ((((monomial (Pi.single b (e b : ℤ) - Pi.single a (e a : ℤ)) : (Puiseux L K)ˣ) :
        Puiseux L K) - 1) ^ k) := by
  have hpole : (0 : L → ℤ) ≤ Pi.single a (e a : ℤ) := Pi.single_nonneg.2 (by positivity)
  have h1 : Bill e v σ h (Pi.single a (e a : ℤ)) (infinity v * log 2)
      (((monomial (Pi.single b (e b : ℤ) - Pi.single a (e a : ℤ)) : (Puiseux L K)ˣ) :
        Puiseux L K) - 1) := by
    rw [sub_eq_add_neg]
    refine Bill.add (b := 0) (c := 0) ?_ ((bill_one.mono le_rfl hh hpole le_rfl).neg)
      (fun hv => by
        subst hv
        rw [infinity_none, one_mul, exp_log two_pos, exp_zero]
        norm_num)
      (fun hv => by simp [infinity, hv])
    simpa [Nat.cast_one, one_mul] using
      bill_ratio_pow (e := e) (σ := σ) (K := K) hab (D := 1) (k := 1) le_rfl hh
  refine (h1.pow k).mono le_rfl hh (fun j => ?_) ?_
  · rw [Pi.smul_apply]
    by_cases hj : j = a
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same, nsmul_eq_mul]
      have : (k : ℤ) ≤ D := by exact_mod_cast hk
      have : (0 : ℤ) < (e j : ℤ) := by exact_mod_cast (e j).pos
      nlinarith
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, smul_zero]
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
      (mul_nonneg (infinity_nonneg v) (log_nonneg one_le_two))

/-- The offset of the ramp gate. -/
def rampGateCost (v : Option Nat.Primes) (N : ℕ) [NeZero N] (A : Type) [Fintype A]
    (D : ℕ) (ea eb : ℕ) (ka : ℤ) : ℝ :=
  2 * rampCost v N A + 2 * D * (wild v ea + wild v eb) +
    infinity v * (|(N * ka : ℝ)| / ea + D * log 2 + 7 * D)

section Cost

variable {ζ : K} (hζ : IsPrimitiveRoot ζ N) {P : (A × ZMod N → ZMod N) → Perm Λ} (d : ℕ)
  (hdiff : ∀ χ, projector ζ P χ ≠ 0 →
    ∀ a, Radicals.cyclicDifference^[d] (fun b => χ (a, b)) = 0)
  (T : (Unit → ZMod N) → Perm Λ) (D : ℕ) {h' : L → ℝ}
include hζ hdiff

/-- The first `D` coefficients of the expansion of the frame at an endpoint. -/
theorem quote_frameAt {q : Endpoint L K A} (hfq : ∀ a, Based (q.root a))
    (Hq : ∀ a, Bill e v σ h 0 (rootCost v N d) (q.root a)) (hkq : 0 ≤ q.k) (hh : 0 ≤ h)
    (hh' : h ≤ h') (hq' : h q.var + infinity v ≤ h' q.var) {k : ℕ} (hk : k < D) :
    Quote e v σ h' 0 (rampCost v N A + 2 * wild v (e q.var) * D)
      ((frameAt e ζ P T q).map (PowerSeries.coeff k)) := by
  have := (quote_rampFrame (e := e) (σ := σ) hζ d hdiff T hfq Hq q.var hkq hh).slide
    q.var k rfl hh' hq'
  refine this.mono_b ?_
  rw [Pi.zero_apply, Int.cast_zero, abs_zero, mul_zero, zero_div, add_zero]
  have : (k : ℝ) ≤ D := by exact_mod_cast hk.le
  have := wild_nonneg v (e q.var)
  nlinarith

/-- The first `D` coefficients of the expansion of the inverse frame at an endpoint. -/
theorem quote_frameInvAt {p : Endpoint L K A} (hfp : ∀ a, Based (p.root a))
    (Hp : ∀ a, Bill e v σ h 0 (rootCost v N d) (p.root a)) (hkp : 0 ≤ p.k) (hh : 0 ≤ h)
    (hh' : h ≤ h') (hp' : h p.var + infinity v ≤ h' p.var) {k : ℕ} (hk : k < D) :
    Quote e v σ h' (Pi.single p.var (N * p.k))
      (rampCost v N A + infinity v * |(N * p.k : ℝ)| / ((e p.var : ℕ) : ℝ) +
        2 * wild v (e p.var) * D)
      ((frameInvAt e ζ P T p).map (PowerSeries.coeff k)) := by
  have := (quote_rampFrameInv (e := e) (σ := σ) hζ d hdiff T hfp Hp p.var hkp hh).slide
    p.var k rfl hh' hp'
  refine this.mono_b ?_
  rw [Pi.single_eq_same, Int.cast_mul, Int.cast_natCast]
  have : (k : ℝ) ≤ D := by exact_mod_cast hk.le
  have := wild_nonneg v (e p.var)
  nlinarith

/-- The cost of the ramp gate at the place `v`: given the cost of the marked roots at both
endpoints (as in `quote_rampFrame`), the gate has the slopes `h'` (increased by the
archimedean unit in the two endpoint variables), a pole in the input variable only, and
offset `rampGateCost`. -/
theorem quote_rampGate {p q : Endpoint L K A} (hpq : p.var ≠ q.var)
    (hfp : ∀ a, Based (p.root a)) (hfq : ∀ a, Based (q.root a))
    (Hp : ∀ a, Bill e v σ h 0 (rootCost v N d) (p.root a))
    (Hq : ∀ a, Bill e v σ h 0 (rootCost v N d) (q.root a))
    (hkp : 0 ≤ p.k) (hkq : 0 ≤ q.k) (hh : 0 ≤ h) (hh' : h ≤ h')
    (hp' : h p.var + infinity v ≤ h' p.var) (hq' : h q.var + infinity v ≤ h' q.var) :
    Quote e v σ h' (Pi.single p.var (N * p.k + 2 * (D * (e p.var : ℤ))))
      (rampGateCost v N A D (e p.var) (e q.var) p.k) (rampGate e D ζ P T p q) := by
  have hh'0 : 0 ≤ h' := hh.trans hh'
  have H := quote_taylorGate
    (fun k hk => quote_frameAt hζ d hdiff T D hfq Hq hkq hh hh' hq' hk)
    (fun k hk => quote_frameInvAt hζ d hdiff T D hfp Hp hkp hh hh' hp' hk)
    (fun k hk => (bill_ratio_sub_one_pow (e := e) (σ := σ) (K := K) hpq
      (D := D) hk.le hh'0))
    (fun k hk => (bill_ratio_pow (e := e) (σ := σ) (K := K) hpq (D := D) hk.le hh'0))
  have hm : (0 : L → ℤ) + (Pi.single p.var (D * (e p.var : ℤ)) +
      Pi.single p.var (D * (e p.var : ℤ))) + Pi.single p.var (N * p.k) =
      Pi.single p.var (N * p.k + 2 * (D * (e p.var : ℤ))) := by
    rw [zero_add, ← Pi.single_add, ← Pi.single_add]
    congr 1
    ring
  rw [hm] at H
  rw [rampGate, centreGate, centre_ratio]
  refine H.mono_b (le_of_eq ?_)
  rw [rampGateCost]
  ring

end Cost

end

end SectionConjecture.LogBound.ScalarGates
