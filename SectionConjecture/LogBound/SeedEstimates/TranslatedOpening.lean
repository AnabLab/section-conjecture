import SectionConjecture.LogBound.SeedEstimates.SeedTicket
import SectionConjecture.LogBound.SeedEstimates.OneReturn

/-!
# Carry the change of the issued zero vertex into the opening

Trmark 189–220 and 370–395. The sampled room reads the original
vertex. An instruction may already act on it by a deck translation.
Lift the change between the two tickets at the full ledger level
before reducing to the measured band.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Ticket

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Matrix HodgeState Schanuel Circuit Letters
open scoped Grid Alphabet

local instance openingDigit : Digit := ⟨2, Nat.prime_two⟩

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} {u : w.Letters}
    (raw issued : Ticket w) (α : u.Program)

/-- Translate the opening at issue time. The change is on the left
of the opening, so its inverse cancels on the right of the return.
The identity also covers a band of length zero. -/
theorem translate_opening {n : ℕ} (deck : GL b.n (ZMod (2 ^ n)) ≃* w.M.G)
    (size : b.R.len ≤ n)
    (down : α.down.comp deck.toMonoidHom = LevelTorsors.reduce size) :
    ∃ T : GL b.n ℤ_[2],
      deck (ArithmeticSystem.toDigitRing n T) = issued.step * raw.step⁻¹ ∧
      w.M.F.push (deck (ArithmeticSystem.toDigitRing n T)) raw.central.1 = issued.central.1 ∧
      ∀ F P : GL b.n ℤ_[2],
        reduceP b.R (P * (T * F)⁻¹) * issued.matrix α =
          reduceP b.R (P * F⁻¹) * raw.matrix α := by
  obtain ⟨T, ht⟩ := OAI.NumberTheory.Transcendence.MumfordTate.J.Global.Graph.surj_redGL
    (n := b.n) ⟨2, Nat.prime_two⟩ n (deck.symm (issued.step * raw.step⁻¹))
  have step : deck (ArithmeticSystem.toDigitRing n T) = issued.step * raw.step⁻¹ :=
    (congrArg deck ht).trans (deck.apply_symm_apply _)
  refine ⟨T, step, ?_, ?_⟩
  · rw [step, ← raw.carries, ← Torsor.push_mul, inv_mul_cancel_right, issued.carries]
  · have red : reduceP b.R T = issued.matrix α * (raw.matrix α)⁻¹ := by
      have low := DFunLike.congr_fun down (ArithmeticSystem.toDigitRing n T)
      change α.down (deck (ArithmeticSystem.toDigitRing n T)) = _ at low
      rw [step, map_mul, map_inv] at low
      exact (low.trans (ArithmeticSystem.toSpool_low size T)).symm
    intro F P
    rw [_root_.mul_inv_rev, ← mul_assoc, map_mul, map_inv, red, _root_.mul_inv_rev, inv_inv]
    simp only [mul_assoc, inv_mul_cancel, mul_one]

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Ticket
