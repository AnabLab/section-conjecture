import SectionConjecture.LogBound.SeedEstimates.IssuedReturn

/-!
# The integral turn at the displaced stationary ray

Trmark 194–212, 426–433. Project the tangential path only after
joining the arithmetic return and the passive leg. The path of
open marks kills the extra transport on the latter. Both corrected
prefixes still enter the comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open Matrix OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Hall}
    {X : ArithmeticSystem 2 Z I} (hX : X.Integral)
    {x y z : Z.Mark}

include hX in
private theorem along_marks (p : Z.Route (Z.loc x) (Z.loc y))
    (γ : Path.Homotopic.Quotient y z) :
    hX.trZ x z (p.trans (Z.sail (γ.map Z.loc))) = hX.trZ x y p := by
  apply ArithmeticSystem.Integral.up_injective
  rw [hX.up_trZ, hX.up_trZ, X.tr_trans x y z, X.tr_sail, one_mul]

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    [Current] {a₀ a b : Ray E.A} {b₀ b₁ b₂ : R →+* ℂ} {u₀ u₁ u₂ : W →+* ℂ}

/-- Use the comparison at the undisturbed expansion point and the
two equal prefix matrices at the ends of the passive path. -/
theorem stationary_turn (m : Z.A →+* W)
    (h₀ : E.Runs a₀ b₀ u₀) (h : E.Runs a b₁ u₁) (k : E.Runs b b₂ u₂)
    (i : u₀.comp m = (Z.loc x).toRingHom) (j : u₁.comp m = (Z.loc y).toRingHom)
    (l : u₂.comp m = (Z.loc z).toRingHom)
    (φ : ℂ →+* ℂ) (base : φ.comp b₀ = b₁) (θ : _root_.Path b₁ b₂)
    (γ : Path.Homotopic.Quotient y z)
    (leg : send m j l (E.up h k (sail θ)) = Z.sail (γ.map Z.loc))
    {A B B' P : GL I ℤ_[2]}
    (square : hX.trZ x y (send m i j (E.up h₀ h (via φ base))) * A = B * P)
    (passive : B = B') :
    hX.trZ x z (send m i l (E.up h₀ k ((via φ base).trans (sail θ)))) * A =
      B' * P := by
  rw [E.up_trans h₀ h k, send_trans m i j l, leg, ← passive, ← square]
  exact congrArg (· * A) (along_marks hX (x := x) (send m i j (E.up h₀ h (via φ base))) γ)

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
