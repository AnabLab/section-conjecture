import SectionConjecture.LogBound.PlaneAnchor.RayGeometry
import SectionConjecture.LogBound.PlaneAnchor.ComponentProjection

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry PlaneEquation
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent

open Betti Cell

section

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {ι : Type} [Finite ι] {y : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)
    [DecidableEq S.o] [DecidableEq S.a] {B : Type} [Fintype B] [DecidableEq B]
    {x : J.Pt}

/-- The component rows of the same pinched loops detect restriction to
the normalization in every marking above this point. -/
def RayLoops.Detects (D : RayCut r L x) (F : RayLoops r L B D) : Prop :=
  ∀ (s : J.Mark) (e : x = J.loc s),
    ∃ u : (single r.I.C).HB (J.seat (J.loc s)) ℚ 1 →ₗ[ℚ] B → ℚ,
    Function.Injective u ∧ ∀ (α : (Cell.cone r.I.cone).HB (J.seat (J.loc s)) ℚ 1)
      (β : (single r.I.Z).HB (J.seat (J.loc s)) ℚ 1), r.I.SameClass s α β →
      ∀ i, loopValue (movePath r e ((F.γ (.inr (.inl i))).map D.f.continuous))
        (singleB (J.seat (J.loc s)) ℚ 1 r.I.Z β) =
          u (pullB (J.seat (J.loc s)) ℚ 1 (inCone r.I.cone) α) i

end

/-- The component part of the pinched loops detects the central
restriction at every mark over the prescribed point. -/
theorem RayLoops.detects_of_projection [Current] [Cell.HBFinite]
    {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {ι : Type} [Finite ι] {y : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)
    [DecidableEq S.o] [DecidableEq S.a] {B : Type} [Fintype B] [DecidableEq B]
    {x : J.Pt} (D : RayCut r L x) (F : RayLoops r L B D) :
    F.Detects r L D := by
  intro s e
  subst e
  obtain ⟨u, hu, read⟩ := r.I.component_projection s F.component F.rank
    (fun i => (F.γ (.inr (.inl i))).map D.f.continuous) fun i t => F.onCurve i t
  exact ⟨u, hu, fun α β hab i => read α β hab i⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
