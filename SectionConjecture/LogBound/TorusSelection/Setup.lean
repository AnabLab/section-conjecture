import SectionConjecture.LogBound.TorusSelection.Nearby

/-!
# The choices preceding the degree parameters

Sections 12 and 17. A common exponent covers the original
jets and all later extensions by rational functions.
-/

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}


open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts

open AV.Local Vertical.Coefficients RowAssembly

open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

variable (l : o.Charts f.π.toProjector)

/-- Data fixed before the two degree parameters. The same
normalized generators are used as the horizontal generators
and as the coordinates of the group. -/
structure Setup where
  g : MarkedSelection.Ground f.π.F p
  pair : ThermalSamples.Pair p g.roof
  Y : Finset l.T.R
  normalized : ∀ y ∈ Y, l.T.origin y = 1
  gen : Algebra.adjoin k (Set.range fun a : Y => a.val) = ⊤
  T : Division.Tower l.sectionAtZero (fun a : Y => a.val)
  A : MarkedJets.Preparation T (fun a : Y => a.val)

omit [IsAlgClosed k] in
/-- Prepare one normalized tower, two families of tests and
the ordinary jet estimate before choosing the torus graph. -/
theorem setup : Nonempty (Setup l) := by
  obtain ⟨g⟩ := MarkedSelection.ground f
  obtain ⟨pair⟩ := ThermalSamples.pair p g.roof
  obtain ⟨Y, hy, hgen, ⟨T⟩⟩ := TorusCharts.tower l.T l.sectionAtZero (PadicAlgCl p)
  obtain ⟨A⟩ := MarkedJets.prepare T (fun a : Y => a.val)
  exact ⟨g, pair, Y, hy, hgen, T, A⟩

variable {l} (e : Setup l)

/-- The growth exponent of both lists is fixed here. Neither
the extra torus functions nor the orders enter it. -/
def Setup.exponent : ℕ := e.A.rate.exponent + e.A.exponent

end
end SectionConjecture.LogBound.TorusSelection
