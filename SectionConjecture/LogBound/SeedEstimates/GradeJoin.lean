import SectionConjecture.LogBound.SeedEstimates.GradeRays
import SectionConjecture.LogBound.SeedEstimates.WindowGrade

/-!
# The grade and both lifted ends at the selected root

The phase on the log cover is fixed before the marks. For the actual
address the two lifts have exactly the value of the prescribed cusp
axis of the issued wire. Both notes are read on these lifts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Period HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Displaced ArchSlice

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {H : Hall} {w : DetectorData X Y} {f : Pass H X.X.H} {a : Y.ι} {c : H.A}
    {ℓ : PrescribedBranch ℂ} {p : EmbeddingReturn H}
    {N : ℕ} {L : Transport.TensorBand} {σ : qbar →+* ℂ}

local notation "g" => grade w f a c ℓ p

theorem at_wire (h : (g).Fits N (ℓ.S true) (rootAngle ℓ)) (v : Wire L ℓ σ) (θ : Spin) :
    let s := swirl (ℓ.S true) θ
    let α := rootAngle ℓ θ
    let τ := phase ℓ α + turn ℓ α
    ∃ (l : (Y.b.arc (g).p.x (g).left).RayLift p.φ s τ)
      (r : (Y.b.arc (g).p.x (g).right).RayLift p.φ s τ),
      (g).mark s α = (Y.V.vine.value l).tensor (Y.V.vine.value r).dual ∧
      ((RayLift.diagram l).cap ℓ.d).point 1 (Tangent.Root.u Y.B.edge.t ℓ.d) =
        v.palette θ (v.axis false) ∧
      ((RayLift.diagram r).cap ℓ.d).point 1 (Tangent.Root.u Y.B.edge.t ℓ.d) =
        v.palette θ (v.axis false) :=
  h.hits θ (e := ℓ.d) ((phase_root ℓ θ).trans (v.active θ false).symm)

end SectionConjecture.LogBound.SeedEstimates.M5
