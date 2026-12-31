import SectionConjecture.LogBound.TorusSelection.SeedSource
import SectionConjecture.LogBound.TorusCharts.PolygonTransport

/-!
# Transport on the joint diagram of the ordinary seeds

Trmark 163–186, [M] 7148–7151. For each seed use its own part of the one translated
cover. Replacing the auxiliary paths by the interpolated polygons preserves the reading
of every named section, hence also the ordered selections in (R4). The marks and the
selections can depend on the auxiliary section and on the lift.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open scoped Polynomial

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']

namespace SeedSpread

variable {B : Centre U N K L'} {σ : k →+* ℂ} (S : SeedSpread B σ)
    {ε : ℝ} {depth : S.Seed → ℕ}
    (boxes : ∀ t, PathBoxes (S.routes t).path (S.routes t).patches ε (depth t + 2))
    {O : OriginChart (Projection.Geometry.target f.π.toProjector)}
    {s : l.φ.W.family.Normalized O} {ι : Type} {z : ι → O.R}
    (r : (S.input depth boxes).joint.OnCover s z σ)

/-- On one joint cover replace just the paths of every seed by polygons through its
regular vertices, keeping all endpoint and path labels. -/
def interpolated : SeedSpread B σ :=
  { S with paths := fun t => (S.paths t).interpolated (boxes t) (r.atSeed t).dropLine }

variable {S} [TopologicalSpace B.Fibre] (h : S.Actual)

/-- The marked cover used for a path is the one belonging to its target section. -/
theorem Actual.transport_interpolated (t : S.Seed) (x : B.Fibre) (a : S.A t) :
    h.transport t x a (((S.interpolated boxes r).paths t).γ x a) =
      h.transport t x a ((S.paths t).γ x a) := by
  let j := S.target t a
  exact congrArg ((h.gen t j).note (h.name t a))
    ((S.paths t).liftEnd_interpolated (boxes t) (r.atSeed t).dropLine
      (h.P t j) (h.y₀ t j) (h.lines t j) (h.marked t j) x a)

/-- The same basis slots generate a subgroup of finite index after interpolation. -/
theorem Actual.generates_interpolated (t : S.Seed) (j : S.J t) (x : B.Fibre) :
    (AddSubgroup.closure (Set.range fun k =>
      h.transport t x (h.slot t j x k)
        (((S.interpolated boxes r).paths t).γ x (h.slot t j x k)))).FiniteIndex := by
  simp only [h.transport_interpolated boxes r]
  exact h.generates t j x

/-- All the seed data, including the marks, section names and original ordered slots,
apply to the interpolated paths on the joint diagram. -/
def Actual.interpolated : (S.interpolated boxes r).Actual :=
  { h with generates := h.generates_interpolated boxes r }

end SeedSpread

end
end SectionConjecture.LogBound.TorusSelection.Coverage
