import SectionConjecture.LogBound.SeedEstimates.FaceVertex

/-!
# Identify the selected cusp vertex with a sheet of the original chart

Retain the whole central fibre, including sheets other than the chosen
one. The equivalence of sheets is defined before a point is picked.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Transport
open VolumeComparison Puiseux MovingGates TraceCharts EndpointBase SheetAlgebras

variable {S : Bottom} (U : Coords S) (M : MarkedChart S)
    {c : S.A} {e : ℕ+} (clear : Clear S.C c M.q) (pitch : Pitch S.C c M.G e)
    (r : Room c M.F e)
    {A : Type} [CommRing A] {β : S.A →+* A} (sep : ClearOver S.C c β)
    {χ : A →+* qbar} (base : M.q = χ.comp β)

local notation "M₀" => M.atVertex c clear e pitch
local notation "U₀" => U.withVertex c

/-- Reindex the room as a room at the cusp. Both the sampled marking
and the evaluation of every function are preserved by this reindexing. -/
theorem on_cusp (hc : c = S.c) (he : e = M.e) (hole : S.c ∈ S.C.holes)
    (full : FullRoom r) :
    ∃ (r₀ : Room S.c M.F M.e) (h : ClearOver S.C S.c β)
      (q : Sol χ (Sheet r sep) ≃ Sol χ (Sheet r₀ h)) (k : r₀.E ≃+* r.E),
      FullRoom r₀ ∧ ∀ δ : Sol χ (Sheet r sep),
        let L := fromSheet U M r₀ h (q δ) base
        L.marking = vertexMarking (M := M₀) (U := U₀)
          (RoomEndpoint.liftThrough M₀ U₀ r (δ.toRingHom.comp (res r sep))
            (by change r.Over M.q _; rw [base]; exact over_res r sep δ)) ∧
        ∀ x : r₀.E, MvPowerSeries.constantCoeff (L.δ x) = δ (res r sep (k x)) := by
  subst c e
  refine ⟨r, sep, Equiv.refl _, RingEquiv.refl _, full, ?_⟩
  intro δ L
  constructor
  · change L.marking = vertexMarking (M := M) (U := U) L
    refine RingHom.ext fun f => HahnSeries.ext (funext fun i => ?_)
    rw [coeff_vertexMarking, ite_eq_left (Or.inl hole)]
  · exact RoomEndpoint.constantCoeff_liftThrough M U r
      (δ.toRingHom.comp (res r sep)) (by rw [base]; exact over_res r sep δ)

end SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift
