import SectionConjecture.LogBound.CurveAnchor.Bridge

/-!
# A strip on the ambient edge

A family of rays built in the multiplier chart uses the original edge.
At the upper boundary the marked point only needs to agree after projection.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open scoped unitInterval

variable [Current] {D U J : Hall} {e : Edge D.A U.A} {x y : D.Pt}
    {p : Path x y} {l : I → Ray e.A}

/-- Project the family on the original edge, keeping the prescribed path
of face points and the two original logarithms. -/
theorem Bridge.follows_at (h : Bridge e p l)
    (a : MarkedRay U e x.toRingHom) (b : MarkedRay U e y.toRingHom)
    (f : Pass U J) (ha : l 0 = a.ray) (hb : l 1 = b.ray)
    (m : I → J.Mark) (cm : Continuous m)
    (eq : ∀ (i : I) (v : U.A →+* ℂ), v.comp e.loc = (l i).point 1 →
      v.comp f.ψ = J.eval (m i)) :
    Follows J (f.sendLift _ _ (a.up b (D.sail ⟦p⟧))) m := by
  let F : e.Square e :=
    ⟨RingHom.id _, RingHom.id _, RingHom.id _, 1, Nat.one_pos, (pow_one _).symm, rfl, rfl⟩
  have sends (c : Ray e.A) : F.Sends c c := by
    refine ⟨fun _ => rfl, fun i _ => ?_⟩
    simp [F]
  exact h.follows a b f F rfl f.ψ rfl (by rw [ha]; exact sends _)
    (by rw [hb]; exact sends _) m cm eq

end SectionConjecture.LogBound.CurveAnchor
