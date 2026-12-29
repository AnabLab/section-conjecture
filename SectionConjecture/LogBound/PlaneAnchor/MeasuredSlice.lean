import SectionConjecture.LogBound.PlaneAnchor.LoopCoordinates
import SectionConjecture.LogBound.PlaneAnchor.PencilTrials
import SectionConjecture.LogBound.PlaneAnchor.SliceEvaluation
import SectionConjecture.LogBound.PlaneAnchor.StarEquation

/-!
# The affine part of the marked pencil on a chosen sheet

For trperiod, Lemma `lem:gen`, C2.12–15, use the cartesian square of the
actual path representatives. The auxiliary lattice basis leaves the two
coordinates, both partials and every numerator unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily

open AlgebraicGeometry MvPolynomial PlaneTest Node
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

variable [Current] {J : Hall} {d : ℕ} {ι R : Type} [Finite ι] [CommRing R]
  {Z : SchFT J.A} {p : R →+* J.A} {a : Terms d → R}
  {z : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)

attribute [local instance] pencilNoetherian

variable (hd : 3 ≤ d) {n : Type} [Fintype n] [DecidableEq n]
  (m : Marking L.P.star.U.H n (Cell.single (model L.coeffsAt).sft) 1) (lat : m.Lattice)
  (u : L.Adjoints hd m) {S : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  (e : S → J.A →+* ℂ)

local notation "P" => L.measured hd m lat u
local notation "G" => analyticPencil e (p ∘ a) b
local notation "par" => (S × (Terms d → ℂ) × ℂ)

set_option maxHeartbeats 400000 in
/-- The affine evaluation uses every given column in its original order. -/
theorem measured_slice (c : (P).LoopCoordinates) (s : L.P.star.U.H.Mark)
    (t : par) (hs : L.P.coords (L.P.star.U.H.loc s) =
      eval₂Hom (e t.1) (splice t.2.1 t.2.2))
    (der : ∀ w : ℂ × ℂ, DifferentiableAt ℂ (G).equation (t, w))
    (N : n → par × ℂ × ℂ → ℂ)
    (num : ∀ i (w : ℂ × ℂ), N i (t, w) = eval₂ (L.P.star.U.H.eval s) ![w.1, w.2]
      (MvPolynomial.map L.P.star.loc.ψ (L.numerator hd m u i))) :
    MarkedPlane.Presentation.SliceData P (c.cart s) G t N := by
  exact (L.presentation hd m lat u).slice_evaluation (s := s) (F := G) (t := t) (B := N)
    (c.cart s) (c.loops s).h
    (fun i => MvPolynomial.map L.P.star.loc.ψ (L.numerator hd m u i))
    (L.measured_A hd m lat u) (fun w => der w.val)
    (star_equation e L.P (p ∘ a) b t (L.P.star.U.H.loc s) hs) (fun w i => num i w.val)

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily
