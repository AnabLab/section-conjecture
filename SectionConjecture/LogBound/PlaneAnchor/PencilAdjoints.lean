import SectionConjecture.LogBound.PlaneAnchor.AdjointFrame
import SectionConjecture.LogBound.PlaneAnchor.PencilRank

/-!
# Adjoint columns on the prescribed pencil

The smoothness certificate of the coefficient chart supplies the unit
minor, and the unpunctured chart supplies the denominator at infinity.
The Betti marking and its lattice are inputs to this construction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent PlaneTest

variable [Current] {J : Hall} {d : ℕ} {ι R : Type} [Finite ι] [CommRing R]
  {Z : SchFT J.A} {p : R →+* J.A} {a : Terms d → R}
  {z : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)

namespace PencilFamily

abbrev coeffsAt : Terms d → L.P.star.U.H.A :=
  L.P.star.loc.ψ ∘ pencil L.P (p ∘ a) b

theorem unit_minor : IsUnit (matrix d (form L.coeffsAt)).det := by
  have h := L.A.unit.map L.c.ψ
  rw [L.A.alg_apply, L.poly, aeval_def, eval₂_comp_left, eval₂_test] at h
  rwa [show L.c.ψ ∘ L.A.X = L.coeffsAt from funext L.coeff] at h

local instance pencilNoetherian : IsNoetherianRing L.P.star.U.H.A :=
  Algebra.FiniteType.isNoetherianRing L.P.star.U.H.E L.P.star.U.H.A

variable (hd : 3 ≤ d) {n : Type} [Fintype n] [DecidableEq n]
  (m : Marking L.P.star.U.H n (Cell.single (model L.coeffsAt).sft) 1) (lat : m.Lattice)

abbrev Adjoints := AdjointFrame L.coeffsAt hd L.infinity_star m

include lat in
theorem adjoints [Comparison] [TopSite.LocalSlice.{0,0}] [BettiMarkingLaws] :
    Nonempty (L.Adjoints hd m) := by
  have : Smooth (model L.coeffsAt).sft.π := L.smooth
  exact adjoint_frame L.coeffsAt hd L.infinity_star m L.dimension lat L.connected L.unit_minor
    (L.adjoint_indices hd m)

variable (u : L.Adjoints hd m)

def measured : MarkedPlane L.P.star.U.H n :=
  letI : Smooth (model L.coeffsAt).sft.π := L.smooth
  u.marked L.coeffsAt hd L.infinity_star m L.dimension L.compat lat

/-- The same numerator is defined over the whole time chart. -/
def numerator (k : n) : MvPolynomial (Fin 2) L.P.Y.A :=
  frameColumn (chosenSplits hd (pencil L.P (p ∘ a) b) L.infinity) (u.e k)

omit [Fintype n] in
theorem on_star (k : n) :
    MvPolynomial.map L.P.star.loc.ψ (L.numerator hd m u k) =
      frameColumn (chosenSplits hd L.coeffsAt L.infinity_star) (u.e k) :=
  frameColumn_natural hd _ L.infinity _ L.infinity_star L.P.star.loc.ψ (fun _ => rfl) _

theorem measured_A (k : n) :
    (L.measured hd m lat u).A k =
      planeEval (patch L.coeffsAt 1) (ratio L.coeffsAt 1 2) (ratio L.coeffsAt 1 0)
        (MvPolynomial.map L.P.star.loc.ψ (L.numerator hd m u k)) := by
  rw [L.on_star hd m u k]
  rfl

theorem measured_unit [Comparison] (s : L.P.star.U.H.Mark) :
    IsUnit ((L.measured hd m lat u).matrix s) := by
  have : Smooth (model L.coeffsAt).sft.π := L.smooth
  exact u.matrix_unit L.coeffsAt hd L.infinity_star m L.dimension L.compat lat s

theorem measured_regular (s : L.P.star.U.H.Mark) (k : n) (hk : k ∈ regularSet u.e) :
    Nonempty ((L.measured hd m lat u).Extension s k) := by
  have : Smooth (model L.coeffsAt).sft.π := L.smooth
  exact u.regular L.coeffsAt hd L.infinity_star m L.dimension L.compat lat s k hk

end PencilFamily
end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
