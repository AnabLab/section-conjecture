import SectionConjecture.LogBound.PlaneAnchor.AxisDomains
import SectionConjecture.LogBound.PlaneAnchor.BranchRadius
import SectionConjecture.LogBound.PlaneAnchor.CircularCuts
import SectionConjecture.LogBound.PlaneAnchor.ComponentEnds

/-!
# Paths on both components of a normalized pencil

For trperiod, Lemma `lem:gen`, C2.12–16, choose the analytic paths
before either of the lifted products is chosen. The joining rims used
for the homology relation and the exterior paths used for integration
then have the same radius and the same branch parameters.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set Smoothing PlaneEquation
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open scoped unitInterval

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J) (x : J.Pt)

local notation "pt" => J.seat x

/-- The points where the affine readings of the joining line cease to apply. -/
def lineInfinity : Set (r.I.J.pt pt) :=
  {y | ¬ PSpace.InChart (r.planeView x ((r.I.l ≫ r.I.π).an pt y)) 1}

namespace AxisDomains

variable {r x} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → J.A →+* ℂ} {p : B} {b : Terms d → J.A}
    {D : FamilyAxes r x e p b} (A : AxisDomains D)
    {N : Type} [DecidableEq N] (M : ComponentBasis N (branchEnds r x ∪ atInfinity r x))

/-- A common system of radii, arcs and complete rims. -/
structure NormalizedPaths (u : ℝ) where
  positive : 0 < u
  curve : RadiusArcs (fun i => (A.c i).map) (atInfinity r x) u
  line : RadiusArcs (fun i => (A.k i).map) (lineInfinity r x) u
  base : M.x ∉ A.curveDisks u
  components : ∀ i t, M.q i t ∉ A.curveDisks u
  closed : IsClosed (A.lineDisks u)ᶜ
  disk : ∀ i : lineEnds r x, Tree.Disk i
  rim : ∀ i, Tree.Rim (disk i) (A.lineDisks u)ᶜ
  cover : ∀ z : ↥((lineEnds r x)ᶜ), z.val ∉ A.lineDisks u ∨ ∃ i, z ∈ (rim i).patch
  apart : ∀ i j, i ≠ j → Disjoint (rim i).patch (rim j).patch
  boundary : ∀ (i : lineEnds r x) (t : I), ((rim i).boundary t).val =
    (A.k i).map (u * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ))

/-- After the component loops have been fixed, every sufficiently small
radius works simultaneously on both components. -/
theorem normalized_paths [Finite N]
    [T2Space (r.I.C.pt pt)] [PathConnectedSpace (r.I.C.pt pt)]
    [T2Space (r.I.J.pt pt)] [PathConnectedSpace (r.I.J.pt pt)]
    (dim : PureDim (r.I.C.pt pt) 1) (dimJ : PureDim (r.I.J.pt pt) 1) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, Nonempty (A.NormalizedPaths M u) := by
  obtain ⟨hc, fc, ac⟩ := branch_avoidance r x
  obtain ⟨hl, fl, al⟩ := line_poles r x
  let : Finite (branchEnds r x) := hc
  let : Finite (lineEnds r x) := hl
  have paths := radius_arcs (S := lineEnds r x) (b := fun i => (A.k i).map)
    (F := lineInfinity r x) dimJ (fun i => (A.k i).center) (fun i => (A.k i).iso) fl al
  have rims := Tree.joining_rims (S := lineEnds r x) (fun i => (A.k i).map)
    (fun i => (A.k i).center) (fun i => (A.k i).disk)
  filter_upwards [M.branch_radius A.c dim fc ac, paths, rims, self_mem_nhdsWithin]
    with u cu ln ri hu
  obtain ⟨⟨a⟩, -, hx, loop⟩ := cu
  obtain ⟨cl, -, k, t, cov, dis, bd⟩ := ri
  exact ⟨⟨hu, a, ln.some, hx, loop, cl, k, t, cov, dis, bd⟩⟩

end AxisDomains
end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
