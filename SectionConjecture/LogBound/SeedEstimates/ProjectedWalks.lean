import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Generator
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations

/-!
# Projecting the generating line to the two marked walks

Trmark 155–174 and 249–267. Pull back the original system along
the two maps of the line. Both marks, including their lifts, must
be the projections of the same source and target. No identification
of marks from equality of locations is used.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix
open ArithmeticSystem.Integral

variable {W : Type} [CommRing W] {u v : W →+* ℂ} {Z J : Hall}
    (map : Z.A →+* W) (s t : Z.Mark)
    (i : u.comp map = (Z.loc s).toRingHom) (j : v.comp map = (Z.loc t).toRingHom)

theorem send_lift (p : Pass Z J) (leg : J.A →+* W)
    (same : map.comp p.ψ = leg)
    (a : u.comp leg = (J.loc (p.lift s)).toRingHom)
    (b : v.comp leg = (J.loc (p.lift t)).toRingHom) (r : Route u v) :
    p.sendLift s t (send map i j r) = send leg a b r := by
  have pa : (Z.loc s).toRingHom.comp p.ψ = (J.loc (p.lift s)).toRingHom := by
    rw [p.loc_lift]; rfl
  have pb : (Z.loc t).toRingHom.comp p.ψ = (J.loc (p.lift t)).toRingHom := by
    rw [p.loc_lift]; rfl
  change send p.ψ pa pb (send map i j r) = _
  rw [send_send]
  exact send_congr same ..

variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}
    {F : SeedFamily n} (good : F.Ready d) (a b : Arc F.B)
    (l m : Pass Z F.B.U)

local notation "O" => VariationTuple.join (F.limb a) (F.limb b)
local notation "X" => ArithmeticSystem.tensor (F.V.toArithmeticSystem.pull l)
  (ArithmeticSystem.dual (F.V.toArithmeticSystem.pull m))
local notation "V" =>
  TensorPresentation.tensor (good.side a) (TensorPresentation.dual (good.side b))

/-- Marks projected from the generating line. -/
def across (s : Z.Mark) : (O).Mark :=
  fun | .inl _ => l.lift s | .inr _ => m.lift s

theorem projected_walks (integral : (X).Integral) (x y : (O).Mark)
    (hx : x = across a b l m s) (hy : y = across a b l m t)
    (leg : ∀ k, ((O).U k).A →+* W)
    (left : map.comp l.ψ = leg (.inl ())) (right : map.comp m.ψ = leg (.inr ()))
    (start : ∀ k, u.comp (leg k) = (O).loc x k)
    (finish : ∀ k, v.comp (leg k) = (O).loc y k) (r : Route u v) :
    integral.trZ s t (send map i j r) =
      (V).tr (x := x) (y := y) (fun k => send (leg k) (start k) (finish k) r) := by
  subst x y
  apply up_injective
  erw [integral.up_trZ, ArithmeticSystem.tensor_tr, ArithmeticSystem.dual_tr,
    ArithmeticSystem.pull_tr _ l, ArithmeticSystem.pull_tr _ m,
    send_lift map s t i j l _ left (start (.inl ())) (finish (.inl ())),
    send_lift map s t i j m _ right (start (.inr ())) (finish (.inr ()))]
  dsimp only [TensorPresentation.tensor, TensorPresentation.dual, SeedFamily.Ready.side]
  erw [map_glTens, map_glDual, up_trZ, up_trZ]
  rfl

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
