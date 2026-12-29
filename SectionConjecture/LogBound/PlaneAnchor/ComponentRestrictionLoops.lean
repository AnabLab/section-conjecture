import SectionConjecture.LogBound.PlaneAnchor.AdaptedPencil
import SectionConjecture.LogBound.PlaneAnchor.ComponentProjection

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry PlaneEquation
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent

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
