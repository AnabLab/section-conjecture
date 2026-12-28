import SectionConjecture.LogBound.AbelianPanel.BettiTranslation
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Dyadic integrality of an odd-denominator Betti translation

The original Betti lattice supplies the integral arithmetic transport.
Only its dyadic completion is needed after changing the relative splitting.
-/

set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {ι : Type} {n : ℕ}

private theorem odd_isUnit (hn : Odd n) : IsUnit (n : ℤ_[2]) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hn.coprime_two_left)

/-- The integral dyadic lift of the rational splitting. -/
def splitZ (num : ι → ℤ) (hn : Odd n) (i : ι) : ℤ_[2] :=
  (num i : ℤ_[2]) * ↑((odd_isUnit hn).unit⁻¹)

theorem splitZ_mul (num : ι → ℤ) (hn : Odd n) (i : ι) :
    (n : ℤ_[2]) * splitZ num hn i = (num i : ℤ_[2]) := by
  rw [splitZ, mul_left_comm, (odd_isUnit hn).mul_val_inv, mul_one]

/-- The same splitting at every finite level, including level one. -/
def splitMod (num : ι → ℤ) (hn : Odd n) (l : ℕ) (i : ι) : ZMod (2 ^ l) :=
  PadicInt.toZModPow l (splitZ num hn i)

theorem splitMod_mul (num : ι → ℤ) (hn : Odd n) (l : ℕ) (i : ι) :
    (n : ZMod (2 ^ l)) * splitMod num hn l i = (num i : ZMod (2 ^ l)) := by
  simpa only [splitMod, _root_.map_mul, map_natCast, map_intCast] using
    congrArg (PadicInt.toZModPow l) (splitZ_mul num hn i)

private theorem splitZ_up (num : ι → ℤ) (hn : Odd n) (r : ι → ℚ)
    (hr : ∀ i, (n : ℚ) * r i = (num i : ℚ)) (i : ι) :
    algebraMap ℤ_[2] ℚ_[2] (splitZ num hn i) = algebraMap ℚ ℚ_[2] (r i) := by
  have hn₀ : n ≠ 0 := fun e => Nat.not_odd_zero (e ▸ hn)
  apply mul_left_cancel₀ (show (n : ℚ_[2]) ≠ 0 from Nat.cast_ne_zero.mpr hn₀)
  calc
    _ = (num i : ℚ_[2]) := by
      simpa only [_root_.map_mul, map_natCast, map_intCast] using
        congrArg (algebraMap ℤ_[2] ℚ_[2]) (splitZ_mul num hn i)
    _ = _ := by
      simpa only [_root_.map_mul, map_natCast, map_intCast] using
        congrArg (algebraMap ℚ ℚ_[2]) (hr i).symm

variable [DecidableEq ι] {R S : Type} [CommRing R] [CommRing S]

/-- Boundary first, with the absolute lifts translated by c. -/
def cycleShift (c : ι → R) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R :=
  Matrix.fromBlocks 1 (Matrix.of fun _ j => c j) 0 1

theorem map_cycleShift (σ : R →+* S) (c : ι → R) :
    (cycleShift c).map σ = cycleShift (fun i => σ (c i)) := by
  ext (i | i) (j | j) <;> simp [cycleShift, Matrix.one_apply, apply_ite σ]

private theorem cycleShift_zero :
    cycleShift (0 : ι → R) = 1 := by
  ext (i | i) (j | j) <;> simp [cycleShift, Matrix.one_apply]

variable [Fintype ι]

theorem cycleShift_mul (c d : ι → R) :
    cycleShift c * cycleShift d = cycleShift (c + d) := by
  simp only [cycleShift, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  ext (i | i) (j | j) <;> simp [add_comm]

def cycleShiftGL (c : ι → R) : GL (Unit ⊕ ι) R where
  val := cycleShift c
  inv := cycleShift (-c)
  val_inv := by rw [cycleShift_mul, add_neg_cancel, cycleShift_zero]
  inv_val := by rw [cycleShift_mul, neg_add_cancel, cycleShift_zero]

variable {H : Hall} {P Q : Panel 2 H (Unit ⊕ ι)}
    (num : ι → ℤ) (hn : Odd n) (r : ι → ℚ) (hr : ∀ i, (n : ℚ) * r i = (num i : ℚ))
    (u : P.Map Q) (hu : u.β = bettiTranslation r)

include hr hu in
private theorem odd_translation_up (s t : H.Mark) (q : H.Route (H.loc s) (H.loc t)) :
    Q.tr s t q * GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (cycleShiftGL (splitZ num hn)) =
      GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (cycleShiftGL (splitZ num hn)) * P.tr s t q := by
  have eq := u.ar s t q
  rw [hu] at eq
  apply Units.ext
  change (Q.tr s t q).val * (cycleShift (splitZ num hn)).map (algebraMap ℤ_[2] ℚ_[2]) =
    (cycleShift (splitZ num hn)).map (algebraMap ℤ_[2] ℚ_[2]) * (P.tr s t q).val
  change (Q.tr s t q).val * (cycleShift r).map (algebraMap ℚ ℚ_[2]) =
    (cycleShift r).map (algebraMap ℚ ℚ_[2]) * (P.tr s t q).val at eq
  rw [map_cycleShift] at eq ⊢
  simp only [splitZ_up num hn r hr]
  exact eq

include hn hr hu in
/-- The translated basis need not be an integral Betti basis over ℤ. -/
theorem integral_of_odd_translation (hQ : Q.toArithmeticSystem.Integral) :
    P.toArithmeticSystem.Integral := by
  intro s t q
  refine ⟨(cycleShiftGL (splitZ num hn))⁻¹ * hQ.trZ s t q * cycleShiftGL (splitZ num hn), ?_⟩
  rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, hQ.up_trZ, mul_assoc,
    odd_translation_up num hn r hr u hu s t q, inv_mul_cancel_left]

include hr hu in
/-- The arithmetic square in the two specified dyadic frames. -/
theorem odd_translation_trZ (hQ : Q.toArithmeticSystem.Integral)
    (hP : P.toArithmeticSystem.Integral) (s t : H.Mark) (q : H.Route (H.loc s) (H.loc t)) :
    hQ.trZ s t q * cycleShiftGL (splitZ num hn) =
      cycleShiftGL (splitZ num hn) * hP.trZ s t q := by
  apply ArithmeticSystem.Integral.up_injective
  rw [_root_.map_mul, _root_.map_mul, hQ.up_trZ, hP.up_trZ]
  exact odd_translation_up num hn r hr u hu s t q

include hr hu in
/-- The actual reduced transports, in the order used by the division rows. -/
theorem odd_translation_mod (hQ : Q.toArithmeticSystem.Integral)
    (hP : P.toArithmeticSystem.Integral) (s t : H.Mark) (q : H.Route (H.loc s) (H.loc t))
    (l : ℕ) :
    (GeneralLinearGroup.map (PadicInt.toZModPow l) (hQ.trZ s t q)).val *
        cycleShift (splitMod num hn l) =
      cycleShift (splitMod num hn l) *
        (GeneralLinearGroup.map (PadicInt.toZModPow l) (hP.trZ s t q)).val := by
  have eq := congrArg (GeneralLinearGroup.map (PadicInt.toZModPow l))
    (odd_translation_trZ num hn r hr u hu hQ hP s t q)
  rw [_root_.map_mul, _root_.map_mul] at eq
  have e : (GeneralLinearGroup.map (PadicInt.toZModPow l) (cycleShiftGL (splitZ num hn))).val =
      cycleShift (splitMod num hn l) := map_cycleShift (PadicInt.toZModPow l) (splitZ num hn)
  rw [← e]
  exact congrArg Units.val eq

end SectionConjecture.LogBound.AbelianPanel
