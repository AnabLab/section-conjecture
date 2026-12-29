import SectionConjecture.LogBound.SeedEstimates.CuspVertex

/-!
# The opened cusp and the closed room of the same seed

Trmark 189–211 and 397–425. Retain the change on both algebras
and all deck transformations before evaluating on any sheet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.MarkedChart

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Transport
open VolumeComparison Puiseux MovingGates TraceCharts EndpointBase

variable {S : Bottom} (U : Coords S) (M : MarkedChart S)
    {c : S.A} {e : ℕ+} (clear : Clear S.C c M.q) (pitch : Pitch S.C c M.G e)
    (r : Room c M.F e) (full : FullRoom r)

local notation "M₀" => M.atVertex c clear e pitch
local notation "U₀" => U.withVertex c

/-- Reindex the entire room, including its polynomial coordinate.
The marking is read at the same closed point via the algebra map. -/
theorem RoomLift.cusp_change (hc : c = S.c) (he : e = M.e) (hole : S.c ∈ S.C.holes) :
    ∃ (r₀ : Room S.c M.F M.e) (full₀ : FullRoom r₀)
      (φ : r₀.E ≃+* r.E) (φD : r₀.D ≃+* r.D),
      φ.toRingHom.comp (algebraMap r₀.D r₀.E) =
        (algebraMap r.D r.E).comp φD.toRingHom ∧
      φD.toRingHom.comp (algebraMap (Polynomial S.A) r₀.D) =
        algebraMap (Polynomial S.A) r.D ∧
      (∀ Q, φ.toRingHom.comp ((full₀.deck Q).choose : r₀.E →ₐ[r₀.D] r₀.E).toRingHom =
        ((full.deck Q).choose : r.E →ₐ[r.D] r.E).toRingHom.comp φ.toRingHom) ∧
      ∀ (x : r.E →+* qbar) (hx : r.Over M.q x), ∃ h : r₀.Over M.q (x.comp φ.toRingHom),
        (RoomEndpoint.liftThrough M U r₀ (x.comp φ.toRingHom) h).marking =
          vertexMarking (M := M₀) (U := U₀) (RoomEndpoint.liftThrough M₀ U₀ r x hx) := by
  subst c e
  refine ⟨r, full, RingEquiv.refl _, RingEquiv.refl _, rfl, rfl, fun _ => rfl, ?_⟩
  intro x hx
  refine ⟨hx, ?_⟩
  let L := RoomEndpoint.liftThrough M U r x hx
  change L.marking = vertexMarking (M := M) (U := U) L
  refine RingHom.ext fun f => HahnSeries.ext (funext fun i => ?_)
  rw [coeff_vertexMarking, ite_eq_left (Or.inl hole)]

end SectionConjecture.LogBound.MarkedCharts.MarkedChart
