import SectionConjecture.LogBound.PlaneAnchor.LoopCoordinates
import SectionConjecture.LogBound.PlaneAnchor.PencilAdjoints

/-!
# Change the lattice basis on the same plane pencil

For trperiod, Lemma `lem:gen`, take the loop representatives in the
affine chart of an adapted marking. Keep all the measured forms and
the original order of the columns from the given adjoint frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent PlaneTest

variable [Current] {J : Hall} {d : ℕ} {ι R : Type} [Finite ι] [CommRing R]
  {Z : SchFT J.A} {p : R →+* J.A} {a : Terms d → R}
  {z : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)

local instance : IsNoetherianRing L.P.star.U.H.A :=
  Algebra.FiniteType.isNoetherianRing L.P.star.U.H.E L.P.star.U.H.A

/-- The adapted loops use the same affine open as the adjoint columns. -/
theorem measured_loops [BettiMarkingLaws] [Comparison] [TopSite.LocalSlice.{0,0}]
    (hd : 3 ≤ d) {n : Type} [Fintype n] [DecidableEq n]
    (m : Marking L.P.star.U.H n (Cell.single (model L.coeffsAt).sft) 1) (lat : m.Lattice)
    (u : L.Adjoints hd m)
    (w : Marking L.P.star.U.H n (Cell.single (model L.coeffsAt).sft) 1) (hw : w.Lattice) :
    ∃ c : (L.measured hd m lat u).LoopCoordinates, c.m = w := by
  obtain ⟨v⟩ := L.adjoints hd w hw
  exact ⟨⟨w, hw, fun s => (v.charts s).γ, fun s => (v.charts s).affine,
    fun s => (v.charts s).projection⟩, rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily
