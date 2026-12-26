import SectionConjecture.LogBound.CurveAnchor.Corrected
import SectionConjecture.LogBound.CurveAnchor.Residue

/-!
# Legendre transport with a prescribed endpoint logarithm

Keep the ray, the actual comparison shift and the logarithm of the
multiplier together. The dyadic residue then has cyclotomic weight
one. Replacing a logarithm by an integral translate changes the
comparison shift by the same power of the positive turn.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily
open Filter Matrix
open scoped Topology unitInterval

local notation "τ" => (2 * Real.pi * Complex.I : ℂ)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {D U : Hall} {e : Edge D.A U.A} {f : Pass U (line E).H} {s t : D.Pt}
    {V : Panel 2 (line E).H Ix} (F : Frame V)

private lemma high_add (k : ℤ) : Tendsto (fun z : ℂ => z + k) high high := by
  apply high_basis.tendsto_right_iff.mpr
  intro i _
  filter_upwards [show {z : ℂ | i < z.im} ∈ high from high_basis.mem_of_mem trivial] with z hz
  simpa using hz

/-- All integral deck changes on a sufficiently high half-plane. -/
theorem Frame.shift_int (k : ℤ) : ∀ᶠ z in high, ∃ e,
    V.shift (F.A.mark z) (F.A.mark (z + k)) e = F.T ^ k := by
  induction k using Int.induction_on with
  | zero =>
    filter_upwards with z
    simp
  | succ n ih =>
    filter_upwards [ih, (high_add n).eventually F.shift] with z h h'
    obtain ⟨d,hd⟩ := h
    obtain ⟨b,hb⟩ := h'
    rw [Int.cast_add, Int.cast_one, ← add_assoc]
    refine ⟨d.trans b, ?_⟩
    rw [V.shift_trans _ _ _ d b, hd, hb, add_comm (n : ℤ), _root_.zpow_add, _root_.zpow_one]
  | pred n ih =>
    filter_upwards [ih, (high_add (-n-1)).eventually F.shift] with z h h'
    obtain ⟨d,hd⟩ := h
    rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, sub_add_cancel] at h'
    obtain ⟨b,hb⟩ := h'
    rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc]
    refine ⟨d.trans b.symm, ?_⟩
    apply mul_left_cancel (a := F.T)
    rw [← hb, ← V.shift_trans _ _ _ _ b, hd, hb]
    conv_rhs => lhs; rw [← _root_.zpow_one F.T]
    rw [← _root_.zpow_add, add_sub_cancel]

/-- A Legendre endpoint, corrected in the sector with the specified logarithm. -/
structure Endpoint (C : Coordinate e f) (F : Frame V) (s : D.Pt) extends Corrected e Ix s where
  log : ℂ
  exp : Complex.exp log = s (e.base C.u)
  changes : F.A.Changes a f (C.value a) log B

namespace Endpoint

variable {F} {C : Coordinate e f} (P : Endpoint C F s) (Q : Endpoint C F t)

private lemma offset_int (c u : ℂ) (k : ℤ) :
    offset (c + k * τ) u = offset c u + k := by
  have hn : τ ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  rw [offset, offset, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [add_right_comm, add_div, mul_div_cancel_right₀ _ hn]

/-- Make an integral change of the chosen logarithm, keeping the ray fixed. -/
def translate (k : ℤ) : Endpoint C F s where
  a := P.a
  B := F.T ^ k * P.B
  log := P.log + k * τ
  exp := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, P.exp]
  changes := by
    have h0 := (C.value_zero P.a).trans P.exp.symm
    have h := (C.high_Z P.a P.log h0).eventually (F.shift_int k)
    filter_upwards [P.changes, h] with i hi gi
    obtain ⟨d, hd⟩ := hi
    obtain ⟨b,hb⟩ := gi
    rw [rayLog, offset_int, ← add_assoc]
    refine ⟨d.trans b, ?_⟩
    exact (V.shift_trans _ _ _ d b).trans (congrArg₂ _ hb hd)

variable [Current]

/-- Dyadic transport with the two endpoint corrections. -/
def tr := Corrected.tr (V.toArithmeticSystem.pull f) P.toCorrected Q.toCorrected

/-- A single negative turn in these coordinates. -/
lemma loop :
    (Corrected.loop (V.toArithmeticSystem.pull f) P.toCorrected).val = 1 - F.N₂ := by
  unfold Corrected.loop Corrected.along
  have h := C.inertia P.a F P.exp P.changes
  erw [h, mul_inv_cancel_right]
  exact F.inverse₂

/-- The residue transforms by the cyclotomic character on the full
arithmetic route space of the face. -/
theorem cyclo (r : D.Route s t) :
    (P.tr Q r).val * F.N₂ = ((D.chi 2 r).val : ℚ_[2]) • (F.N₂ * (P.tr Q r).val) :=
  Corrected.cyclo _ _ _ r F.N₂ F.square_N₂ P.loop Q.loop

end Endpoint
end SectionConjecture.LogBound.CurveAnchor.Legendre
