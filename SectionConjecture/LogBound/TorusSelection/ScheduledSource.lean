import SectionConjecture.LogBound.TorusSelection.ScheduleFinite
import SectionConjecture.LogBound.TateSeeds.Install
import SectionConjecture.LogBound.SeedEstimates.Program

/-!
# The scalar mesh on the booked routes

Trchoice 348–425 and trcal 194–232. Keep the source and its row
before the phases are known. The issued mesh is the relabelling of
these same sources at every mode. A plan with no wires needs no
chosen scalar source.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.TorusSelection.Coverage

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter
open SeedEstimates
open scoped Grid Alphabet

namespace ScheduleTemplates

variable (S : ScheduleTemplates) {k η J ε : ℝ} (v : SeedEstimates.Program k η J ε)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- A scalar registration at one wire, with its frame bound and
probe weight. The row actions on this route are the actual labels
used by the mesh of the program. -/
structure ScalarSource (z : v.B × Fin v.N) where
  route : CuspRoute Unit
  rows : CuspRoute.Rows (band v.ι v.p z) route
  frame : ℝ
  weight : ℕ
  booked : S.Scalar
  used : (S.scalar booked).Used route (band v.ι v.p z) v.temp frame weight

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The installed arithmetic paths on the same issued program. -/
structure Sources where
  source : ∀ z, S.ScalarSource v z
  paths : ∀ z, CuspPath.Family v.P v.o v.d (band v.ι v.p z)
  mesh : v.mesh = tateMesh paths
  labels : ∀ z l i, (paths z l i).toCuspRoute =
    (source z).route.labels ((source z).rows.ρ l i) ((source z).rows.shear l i)

end ScheduleTemplates
end SectionConjecture.LogBound.TorusSelection.Coverage
end
