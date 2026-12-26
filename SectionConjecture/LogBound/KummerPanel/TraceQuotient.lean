import SectionConjecture.LogBound.KummerPanel.Arithmetic

/-!
# The integral trace quotient of the two pullbacks

Trmark 306–332, 348–399. On the Hom block use the two functionals
paired with N and I. Keep the actual integral N, including the cusp
width. The transformation formula works over each finite ring even
when reduction enlarges the centralizer.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open PeriodLemmas.Kummer PeriodSystems.TateCharacter

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.etaleAnFacts
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory.holds

variable {R n : Type} [CommRing R] [Fintype n]

/-- Pair a map from the first pullback to the second with the two
fixed matrices (N,I) in the opposite Hom. -/
def quotient (N X : Matrix n n R) : Fin 2 → R := ![trace (N * X), trace X]

variable [DecidableEq n]

/-- Transformation of the integral span in the opposite Hom. -/
theorem dual_span {N : Matrix n n R} (hn : N * N = 0) {χ κ : R} {A B : GL n R}
    (ha : A.val * N = χ • (N * A.val)) (hb : B.val = (1 - κ • N) * A.val) (a b : R) :
    A.val * (a • N + b • (1 : Matrix n n R)) * (B⁻¹).val =
      (χ * a + κ * b) • N + b • (1 : Matrix n n R) := by
  have hi : (1 + κ • N) * B.val = A.val := by
    rw [hb, ← mul_assoc, mul_sub, mul_one, add_mul, one_mul, Matrix.smul_mul,
      Matrix.mul_smul, hn, smul_zero, smul_zero, add_zero, add_sub_cancel_right, one_mul]
  have h : A.val * (B⁻¹).val = 1 + κ • N := by rw [← hi, mul_assoc, Units.mul_inv, mul_one]
  rw [mul_add, Matrix.mul_smul, ha, Matrix.mul_smul, mul_one, add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, mul_assoc, h, mul_add,
    mul_one, Matrix.mul_smul, hn, smul_zero, add_zero, smul_add, smul_smul,
    smul_smul, add_smul, mul_comm a, mul_comm b, add_assoc, add_comm (b • (1 : Matrix n n R))]

/-- Transformation of the trace pair on the original Hom. -/
theorem quotient_change {N : Matrix n n R} (hn : N * N = 0) {χ : Rˣ} {κ : R} {A B : GL n R}
    (ha : A.val * N = (χ : R) • (N * A.val)) (hb : B.val = (1 - κ • N) * A.val)
    (X : Matrix n n R) :
    quotient N (B.val * X * (A⁻¹).val) =
      (lowerUnit χ⁻¹ (-((χ⁻¹ : Rˣ) : R) * κ)).val *ᵥ quotient N X := by
  have hi : (A⁻¹).val * (N * A.val) = ((χ⁻¹ : Rˣ) : R) • N := by
    have aux : (χ : R) • ((A⁻¹).val * (N * A.val)) = N := by
      rw [← Matrix.mul_smul, ← ha, ← mul_assoc, Units.inv_mul, one_mul]
    have h := congrArg (fun X => ((χ⁻¹ : Rˣ) : R) • X) aux
    simpa only [smul_smul, Units.inv_mul, one_smul] using h
  have hp : N * B.val = N * A.val := by
    rw [hb, ← mul_assoc, mul_sub, mul_one, Matrix.mul_smul, hn, smul_zero, sub_zero]
  have hq : (A⁻¹).val * B.val = 1 - κ • (((χ⁻¹ : Rˣ) : R) • N) := by
    rw [hb, sub_mul, one_mul, Matrix.smul_mul, mul_sub, Units.inv_mul, Matrix.mul_smul, hi]
  ext i
  fin_cases i
  · change trace (N * (B.val * X * (A⁻¹).val)) = _
    rw [← mul_assoc, ← mul_assoc, hp, trace_mul_cycle, hi, Matrix.smul_mul, trace_smul]
    simp [mulVec, dotProduct, Fin.sum_univ_two, quotient]
  · change trace (B.val * X * (A⁻¹).val) = _
    rw [trace_mul_cycle, hq, sub_mul, one_mul, Matrix.smul_mul, Matrix.smul_mul, trace_sub,
      trace_smul, trace_smul]
    simp [mulVec, dotProduct, Fin.sum_univ_two, quotient]
    ring

variable {H : Hall} {y : H.Aˣ} {z : C(H.Mark, ℂ)} {s t : H.Mark}
  (r : H.Route (H.loc s) (H.loc t))

/-- At a finite level this is exactly the reduction of the Kummer
panel's dyadic transport in its integral basis. -/
theorem quotient_transport (b : ℕ) {N : Matrix n n (ZMod (2 ^ b))} (hn : N * N = 0)
    {A B : GL n (ZMod (2 ^ b))}
    (ha : A.val * N = PadicInt.toZModPow b (scale 2 r : ℤ_[2]) • (N * A.val))
    (hb : B.val = (1 - PadicInt.toZModPow b (shift 2 y (z s) (z t) r) • N) * A.val)
    (X : Matrix n n (ZMod (2 ^ b))) :
    quotient N (B.val * X * (A⁻¹).val) =
      ((intTr (y := y) (z := z) s t r).val.map (PadicInt.toZModPow b)) *ᵥ quotient N X := by
  let f : ℤ_[2] →+* ZMod (2 ^ b) := PadicInt.toZModPow b
  rw [quotient_change hn (χ := Units.map f.toMonoidHom (scale 2 r)) ha hb]
  change _ = (GeneralLinearGroup.map f (intTr (y := y) (z := z) s t r)).val *ᵥ _
  rw [intTr, map_lowerUnit, map_inv, map_mul, map_neg]
  rfl


/-- In particular the lower-left coefficient on a change of marking
is the positive integer number of turns, reduced at the given level. -/
theorem quotient_dock (hz : ∀ u, Complex.exp (z u) = H.eval u y)
    (e : H.loc s = H.loc t) (b : ℕ) {N : Matrix n n (ZMod (2 ^ b))} (hn : N * N = 0)
    {A B : GL n (ZMod (2 ^ b))} (ha : A.val * N = N * A.val)
    (hb : B.val = (1 + (deck hz s t e : ZMod (2 ^ b)) • N) * A.val)
    (X : Matrix n n (ZMod (2 ^ b))) :
    quotient N (B.val * X * (A⁻¹).val) =
      (lowerUnit 1 (deck hz s t e : ZMod (2 ^ b))).val *ᵥ quotient N X := by
  have h := quotient_transport (y := y) (z := z) (H.dock e) b hn (A := A) (B := B)
  rw [scale_dock, shift_dock hz, intTr_dock hz] at h
  have he := h (by simpa using ha) (by simpa using hb) X
  change _ = (GeneralLinearGroup.map (PadicInt.toZModPow b) (lowerUnit 1 (deck hz s t e : ℤ_[2]))).val *ᵥ _ at he
  rw [map_lowerUnit, map_one, map_intCast] at he
  exact he

/-- A square-zero, nonzero integral matrix has a nonzero off-diagonal
entry, in any basis. -/
private theorem off_diag {N : Matrix n n ℤ_[2]} (hne : N ≠ 0) (hn : N * N = 0) :
    ∃ i j, i ≠ j ∧ N i j ≠ 0 := by
  by_contra! h
  apply hne
  ext i j
  by_cases hij : i = j
  · subst j
    have hi : N i i * N i i = 0 := by
      have he := congrArg (fun X => X i i) hn
      change (N * N) i i = 0 at he
      rw [Matrix.mul_apply, Finset.sum_eq_single i] at he
      · exact he
      · intro j _ hj
        rw [h j i hj, mul_zero]
      · simp
    exact (mul_eq_zero.mp hi).elim id id
  · exact h i j hij

/-- The lattice image contains the whole target scaled by one fixed
power of two. No division of the nilpotent matrix is necessary. -/
theorem index_bound (N : Matrix n n ℤ_[2]) (hne : N ≠ 0) (hn : N * N = 0) :
    ∃ j : ℕ, ∀ v : Fin 2 → ℤ_[2], ∃ X, quotient N X = (2 ^ j : ℤ_[2]) • v := by
  obtain ⟨i, j, hij, ha⟩ := off_diag hne hn
  let a := N i j
  let w : ℤ_[2] := ((PadicInt.unitCoeff ha)⁻¹ : ℤ_[2]ˣ)
  have hw : w * N i j = 2 ^ a.valuation := by
    calc
      _ = w * (↑(PadicInt.unitCoeff ha) * 2 ^ a.valuation) := by
        exact congrArg (w * ·) (by simpa [a] using PadicInt.unitCoeff_spec ha)
      _ = _ := by rw [← mul_assoc, show w * ↑(PadicInt.unitCoeff ha) = 1 from Units.inv_mul _, one_mul]
  refine ⟨a.valuation, fun v =>
    ⟨single j i (w * (v 0 - N i i * v 1)) + single i i (w * N i j * v 1), ?_⟩⟩
  ext k
  fin_cases k
  · change trace (N * _) = 2 ^ a.valuation * v 0
    rw [mul_add, trace_add, trace_mul_comm, trace_single_mul, trace_mul_comm, trace_single_mul,
      smul_eq_mul, smul_eq_mul, ← hw]
    ring
  · change trace _ = 2 ^ a.valuation * v 1
    rw [trace_add, trace_single_eq_of_ne j i _ hij.symm, trace_single_eq_same, zero_add, hw]

/-- The precision needed to read scaled coordinates is additive. -/
theorem scaled_eq_iff (b j : ℕ) (x y : ℤ_[2]) :
    PadicInt.toZModPow (j + b) (2 ^ j * x) = PadicInt.toZModPow (j + b) (2 ^ j * y) ↔
    PadicInt.toZModPow b x = PadicInt.toZModPow b y := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton, pow_add, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  norm_num
  exact mul_dvd_mul_iff_left (pow_ne_zero j (by norm_num : (2 : ℤ_[2]) ≠ 0))

omit [DecidableEq n] in
/-- At level j+b the reduced matrix determines the unscaled target
at level b on the sublattice of scaled pairs. -/
theorem read_scaled (b j : ℕ) (N X Y : Matrix n n ℤ_[2])
    (v w : Fin 2 → ℤ_[2]) (hx : quotient N X = (2 ^ j : ℤ_[2]) • v)
    (hy : quotient N Y = (2 ^ j : ℤ_[2]) • w)
    (he : X.map (PadicInt.toZModPow (j+b)) = Y.map (PadicInt.toZModPow (j+b))) :
    ∀ i, PadicInt.toZModPow b (v i) = PadicInt.toZModPow b (w i) := by
  intro i
  rw [← scaled_eq_iff b j]
  change PadicInt.toZModPow _ (((2 ^ j : ℤ_[2]) • v) i) =
    PadicInt.toZModPow _ (((2 ^ j : ℤ_[2]) • w) i)
  rw [← hx, ← hy]
  let f : ℤ_[2] →+* ZMod (2 ^ (j + b)) := PadicInt.toZModPow (j+b)
  have ht (A : Matrix n n ℤ_[2]) : f (trace A) = trace (A.map f) := by
    simp [trace]
  change f _ = f _
  change X.map f = Y.map f at he
  fin_cases i <;> simp [quotient, ht, Matrix.map_mul, he]

end SectionConjecture.LogBound.KummerPanel
