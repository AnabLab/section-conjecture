import SectionConjecture.LogBound.PlaneAnchor.MeasuredSlice
import SectionConjecture.LogBound.PlaneAnchor.PencilDifferentiable
import SectionConjecture.LogBound.PlaneAnchor.ReadNumerators

/-!
# One set of numerator functions before choosing the two loop bases

In trperiod, Lemma `lem:gen`, C2.12–15, an adjoint column specializes to
the same polynomial everywhere along the central fibre. Keep the actual
affine evaluation on every marked lift, with the same column order. The
two lattices can be chosen later and independently.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily

open AlgebraicGeometry Filter Topology MvPolynomial PlaneTest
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
  (e : S → J.A →+* ℂ) (x : S)

local notation "P" => L.measured hd m lat u
local notation "par" => (S × (Terms d → ℂ) × ℂ)

/-- A single family for the neck readings, the paired arc discs and all
marked Cartesian fibres in both systems of loop coordinates. -/
theorem twin_slices (he : ∀ r, AnalyticAt ℂ (fun y => e y r) x) :
    ∃ N : n → par × ℂ × ℂ → ℂ,
      (∀ i g w, AnalyticAt ℂ (N i) ((x, g, 0), w)) ∧
      (∀ i y g w, N i ((y, g, 0), w) = N i ((y, 0, 0), w)) ∧
      ∀ g, ∀ᶠ t : par in 𝓝 (x, g, (0 : ℂ)), ∀ s : L.P.star.U.H.Mark,
        L.P.coords (L.P.star.U.H.loc s) = eval₂Hom (e t.1) (splice t.2.1 t.2.2) →
        ∀ c : (P).LoopCoordinates, MarkedPlane.Presentation.SliceData P (c.cart s)
          (analyticPencil e (p ∘ a) b) t N := by
  obtain ⟨N, hol, face, star⟩ := L.read_numerators hd m u e x he
  refine ⟨N, hol, fun i y g w => (face i y g w).trans (face i y 0 w).symm, ?_⟩
  intro g
  filter_upwards [pencil_differentiable e (p ∘ a) b x g he] with t der
  intro s hs c
  exact L.measured_slice hd m lat u e c s t hs der N (star t s hs)

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily
