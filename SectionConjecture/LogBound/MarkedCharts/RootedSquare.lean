import SectionConjecture.LogBound.MarkedCharts.TableLevel

/-!
# The square of the transported frames

Trmark 194–212 and 299–318. The hot frame transported along a chart and
the limiting frame are read on one open sheet. Freeness of the frame
torsor turns their equality into a matrix identity, and the reduction of
the issued square restores the two prefixes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCharts.TableLevel

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds

/-- Restore both prefixes in the square comparing the transported hot
frame and the limiting frame on the same open sheet. -/
theorem rooted_square {A : Type} [CommRing A] {I : Type} [Fintype I] [DecidableEq I]
    {D : PuncturedLineData A} {S : Bottom} {n : ℕ} {M : MarkedChart S}
    {F : Torsor D.B (GL I (ZMod (2 ^ n)))}
    (a : TableLevel M D F) {x : D.B →+* ℂ} (w : Sol x F.A)
    (P Z A₀ A₁ B₀ B₁ : GL I (ZMod (2 ^ n))) (L : M.G)
    (square : Z * A₀ = A₁ * P)
    (carried : M.F.push L
        ((F.push (B₀ * A₀⁻¹) w.toRingHom).comp a.read.toRingHom) =
      (F.push (B₁ * A₁⁻¹) (F.push Z w.toRingHom)).comp a.read.toRingHom) :
    B₁ * P = a.deck.symm L * B₀ := by
  have moved : F.push (a.deck.symm L * (B₀ * A₀⁻¹)) w.toRingHom =
      F.push (B₁ * A₁⁻¹ * Z) w.toRingHom := by
    rw [F.push_mul (a.deck.symm L), F.push_mul (B₁ * A₁⁻¹)]
    refine (RingHom.cancel_right (f := a.read.toRingHom) a.read.surjective).mp ?_
    refine (a.push (a.deck.symm L) _).symm.trans ?_
    rw [a.deck.apply_symm_apply, carried]
  have free : a.deck.symm L * (B₀ * A₀⁻¹) = B₁ * A₁⁻¹ * Z :=
    (F.bijective_pushSol w).injective (Sol.ext (RingHom.congr_fun moved))
  calc B₁ * P = B₁ * A₁⁻¹ * Z * A₀ := by
        rw [mul_assoc, square, mul_assoc, inv_mul_cancel_left]
    _ = a.deck.symm L * B₀ := by
        rw [← free, mul_assoc, inv_mul_cancel_right]

end SectionConjecture.LogBound.MarkedCharts.TableLevel
