import SectionConjecture.LogBound.KummerPanel.RootTransport
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFrame

/-!
# Change of an integral frame under a deck transformation

The coordinate change is the integral lift of the rational shift.
On the right of the actual sector frame the inverse matrix acts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix

local instance : Digit := ⟨2, Nat.prime_two⟩

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
  {V : ArithmeticSystem 2 H n} {h : V.Integral}

theorem frame_dock (P : ArithmeticSystem.TorsorFrame h) (b : ℕ)
    {s t : H.Mark} (e : H.loc s = H.loc t) (T : GL n ℤ_[2])
    (ht : GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) T =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (V.shift s t e))
    (a : P.T b) :
    P.frame b t a = P.frame b s ((P.T b).act (ArithmeticSystem.toDigitRing b T)⁻¹ a) := by
  have he : h.trZ s t (H.dock e) = T := by
    apply ArithmeticSystem.Integral.up_injective
    rw [h.up_trZ, V.tr_dock, ht]
  have hc := P.tr_frame b s t (H.dock e)
  rw [he] at hc
  have hd : ((H.dock e).sol (P.frame b s)).toRingHom = (P.frame b s).toRingHom :=
    H.sol_via (x := H.loc s) (y := H.loc t) (.id ℂ) (fun a => DFunLike.congr_fun e a) _
  exact (DFunLike.congr_fun hc.symm a).trans (RingHom.congr_fun hd _)

/-- Reduce the integral logarithm of the transvection. -/
def reduced (T : GL n ℤ_[2]) (b : ℕ) : Matrix n n (ZMod (2 ^ b)) :=
  (T.val - 1).map (PadicInt.toZModPow b)

theorem reduced_square (T : GL n ℤ_[2]) (hs : (T.val - 1) ^ 2 = 0) (b : ℕ) :
    reduced T b * reduced T b = 0 := by
  let i := (PadicInt.toZModPow (p := 2) b).mapMatrix (m := n)
  change i (T.val - 1) * i (T.val - 1) = 0
  rw [← map_mul, ← pow_two, hs, map_zero]

theorem rotation_reduced (T : GL n ℤ_[2]) (hs : (T.val - 1) ^ 2 = 0) (b : ℕ) :
    rotation (reduced_square T hs b) 1 = (ArithmeticSystem.toDigitRing b T)⁻¹ := by
  apply inv_injective
  rw [inv_inv]
  apply Units.ext
  change 1 + PadicInt.toZModPow b (1 : ℤ_[2]) • reduced T b =
    T.val.map (PadicInt.toZModPow b)
  let i := (PadicInt.toZModPow (p := 2) b).mapMatrix (m := n)
  rw [map_one, one_smul]
  change 1 + i (T.val - 1) = i T.val
  rw [map_sub, map_one, add_sub_cancel]

end SectionConjecture.LogBound.KummerPanel
