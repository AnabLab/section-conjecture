import SectionConjecture.LogBound.JointPlan.Centres.AffinePeriods
import SectionConjecture.LogBound.JointPlan.Centres.ConjugatePeriods
import SectionConjecture.LogBound.Trace.Estimate

/-!
# The relative period markings in the integral and torsion charts

Trperiod 1050–1096, trrank 24–36. The holomorphic period
of the endpoint is subtracted in the integral path coordinates.
In the arc chart the rational displacement of the torsion splitting
cancels that constant. The other half of the marking can use
arbitrary lifts of the conjugate rows.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.PeriodMarking

noncomputable section

open MvPolynomial ShortTranslations Matrix

variable {g h : ℕ}

/-- Read the real period basis of the working box with the same
cycle indices and the holomorphic half of the symmetric indices. -/
def fromBox (B : Trace.Basis g) :
    (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin (2 * g / 2) → ℂ) :=
  B.toLinearEquiv.trans (LinearEquiv.piCongrLeft ℝ (fun _ => ℂ)
    (finCongr (Nat.mul_div_cancel_left g (by decide : 0 < 2)).symm))

variable (e : Even h) (B : (Fin h → ℝ) ≃ₗ[ℝ] (Fin (h / 2) → ℂ))
  (l : Fin (h / 2) → ℂ) (offset : Fin h → ℝ) (lower : Fin h → ℂ)

private def constants (j : Fin h) : ℂ :=
  if hj : j.val < h / 2 then
    let i : Fin (h / 2) := ⟨j.val, hj⟩
    B offset i - l i
  else lower j

private theorem constants_first (i : Fin (h / 2)) :
    constants B l offset lower (holomorphic e i) = B offset i - l i := by
  have he : (holomorphic e i).val = i.val := rfl
  have hi : (holomorphic e i).val < h / 2 := he.symm ▸ i.isLt
  rw [constants, dite_eq_left hi]
  rfl

/-- Marking with an arbitrary path displacement. Only the first
half of the constants is determined by the holomorphic periods. -/
def relative : PeriodMarking e :=
  ofMatrix (constants B l offset lower) e (periods_unit e B) (periods_conjugate e B)

/-- The marked holomorphic generators give the holomorphic part
of the path pairing on every real cycle. -/
theorem relative_eval (x : Fin h → ℝ) (i : Fin (h / 2)) :
    eval (fun j => (x j : ℂ)) ((relative e B l offset lower).coord (X (holomorphic e i))) =
      B (x + offset) i - l i := by
  change eval (fun j => (x j : ℂ)) (affineEquiv (constants B l offset lower)
    (periods_unit e B) (X (holomorphic e i))) = _
  rw [affineEquiv_X]
  have he (c : Fin h → ℂ) (j : Fin h) :
      eval (fun r => (x r : ℂ)) (affine (periods e B) c j) =
        (periods e B *ᵥ (fun r => (x r : ℂ))) j + c j := by
    simp [affine, Matrix.mulVec, dotProduct]
  rw [he, constants_first, periods_real, map_add, Pi.add_apply, add_sub_assoc]

/-- Period coordinates of the rational path with the given denominator. -/
def displacement (m : Fin h → ℤ) (n : ℕ) (j : Fin h) : ℝ := (m j : ℝ) / n

variable (m : Fin h → ℤ) {n : ℕ} (hn : n ≠ 0)
  (hl : B (fun j => (m j : ℝ)) = (n : ℝ) • l)

include hn hl in
theorem displacement_log : B (displacement m n) = l := by
  have hc : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  apply smul_right_injective _ hc
  dsimp only
  rw [← B.map_smul, ← hl]
  congr 1
  ext j
  simp [displacement, hc, mul_div_cancel₀]

include hn hl in
/-- The torsion splitting has zero holomorphic periods at the
origin, including when the lower-weight lifts have nonzero constants. -/
theorem torsion_zero (j : Fin h) (hj : j.val < h / 2) :
    constantCoeff ((relative e B l (displacement m n) lower).coord (X j)) = 0 := by
  obtain ⟨i, rfl⟩ := (holomorphic_iff e j).mp hj
  unfold relative
  rw [constant_ofMatrix, constants_first, displacement_log B l m hn hl, sub_self]

include hn hl in
/-- Evaluation at the origin of the arc polynomial removes Hodge
index zero at every request degree. -/
theorem omitted_torsion (d : ℕ) :
    omittedIndex ((relative e B l (displacement m n) lower).coefficients d).basis = 0 :=
  omittedIndex_eq_zero_of_zero_constant _ d (torsion_zero e B l lower m hn hl)

/-- Use one integral-path marking and one torsion marking. Each
side has its own cycle basis, endpoint logarithm and complementary
generators. The first chart takes the original path as origin. -/
def pair (basis : Bool → (Fin h → ℝ) ≃ₗ[ℝ] (Fin (h / 2) → ℂ))
    (log : Bool → Fin (h / 2) → ℂ) (c : Bool → Fin h → ℂ)
    (m : Fin h → ℤ) (n : ℕ) (arc : Bool) : PeriodMarking e :=
  relative e (basis arc) (log arc) (if arc then displacement m n else 0) (c arc)

variable (basis : Bool → (Fin h → ℝ) ≃ₗ[ℝ] (Fin (h / 2) → ℂ))
  (log : Bool → Fin (h / 2) → ℂ) (c : Bool → Fin h → ℂ)

/-- The integral chart uses the unshifted formula of eq:path. -/
theorem pair_common (x : Fin h → ℝ) (i : Fin (h / 2)) :
    eval (fun j => (x j : ℂ)) ((pair e basis log c m n false).coord (X (holomorphic e i))) =
      basis false x i - log false i := by
  simp only [pair, Bool.false_eq_true, ite_false, relative_eval, add_zero]

/-- After translation by the torsion path, the arc chart at time
zero has the absolute holomorphic periods on all real cycles. -/
theorem pair_arc (hn : n ≠ 0)
    (hl : basis true (fun j => (m j : ℝ)) = (n : ℝ) • log true)
    (x : Fin h → ℝ) (i : Fin (h / 2)) :
    eval (fun j => (x j : ℂ)) ((pair e basis log c m n true).coord (X (holomorphic e i))) =
      basis true x i := by
  simp only [pair, ite_true, relative_eval, map_add, Pi.add_apply,
    displacement_log (basis true) (log true) m hn hl, add_sub_cancel_right]

/-- The vanishing input to the choice of reference in Lemma 17.1. -/
theorem pair_zero (hn : n ≠ 0)
    (hl : basis true (fun j => (m j : ℝ)) = (n : ℝ) • log true)
    (j : Fin h) (hj : j.val < h / 2) :
    constantCoeff ((pair e basis log c m n true).coord (X j)) = 0 :=
  torsion_zero e (basis true) (log true) (c true) m hn hl j hj

end
end SectionConjecture.LogBound.JointPlan.Centres.PeriodMarking
