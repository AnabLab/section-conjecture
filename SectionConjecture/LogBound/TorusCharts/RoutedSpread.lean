import SectionConjecture.LogBound.TorusCharts.SeparatedCentre
import SectionConjecture.LogBound.TorusCharts.EndpointPolynomials

/-!
# One translated chart for the routes

Row A6 of #2098 (part of #2719). This puts the pieces on one translated chart, with all the
data fixed before the torsion point (trperiod 1129–1155, trmark 95–119 and 175–186):
* the reading of the generic data (`marking_spread`);
* the separated unit of one coordinate (`separated_spread`);
* the routes, with the endpoint polynomials of row A4 (`Routes.endpoints_spec`);
* one positive slack for the interpolation in the path boxes (`Routes.uniform`).

The routes and their boxes are given on every centre, since the centre is chosen first. The
endpoint polynomials must read as the fixed endpoints on every centre. On the punctured line
of the seeds they are constants (`LineData.endpoints_punctured`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV AV Vertical TorusCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}

local notation "R" => MvPolynomial (Fin f.π.a) U.C.R

variable {K Ω I : Type} [Field K] [CharZero K]
    [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
    [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
    [Field Ω] [Algebra K Ω] [Finite I] (x : I → Ω)
    (tests : Set (MvPolynomial I (MvPolynomial (Fin f.π.a) U.C.R)))

local notation "L" => markingField K x
local notation "ρ" => algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K

/-- **The routes on one translated chart** (row A6). Given routes with path boxes on every
centre and endpoint polynomials reading as their fixed endpoints, there are:
* a centre with a reading of the generic data and the separated unit of the coordinate `i`;
* a translated chart of the diagram of its routes, with the prescribed endpoints;
* one positive slack `δ` for which the interpolation follows the paths in their boxes. -/
theorem Setup.routed_spread (e : Setup l) (a : U.At 0)
    (one : ∀ i, evaluate a.χ (U.t.values 0) (U.z i) = 1)
    (hx : ∀ i, IsAlgebraic K (x i)) (ht : tests.Finite) (i : _)
    {E A Q : Type} [Fintype E] [Fintype A] [Fintype Q] (σ : k →+* ℂ) {M : ℕ} {ε : ℝ}
    (routes : ∀ B : Centre U (2 * p) K L, B.Routes E A Q)
    (boxes : ∀ B : Centre U (2 * p) K L,
      PathBoxes (routes B).path (routes B).patches ε (M + 2))
    (ends : E → MvPolynomial I R)
    (hends : ∀ (B : Centre U (2 * p) K L)
      (v : GenericData.Reading ρ x (baseMap x B) B.M.e tests) (e' : E),
        eval₂Hom (baseMap x B) v.coord (ends e') = (routes B).fixed e') :
    ∃ (B : Centre U (2 * p) K L) (v : GenericData.Reading ρ x (baseMap x B) B.M.e tests),
      B.T ≠ 0 ∧ IsUnit ((B.chart.y i).val - 1) ∧
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      ∃ r : ((routes B).diagram (boxes B)).OnCover l.sectionAtZero (fun g : e.Y => g.val) σ,
        (∀ j ∉ ((routes B).diagram (boxes B)).move,
          r.w j = v.atMap (RingHom.id _) (Centre.Routes.endpoints (A := A) (m := M) ends j)) ∧
        IsUnit ((r.P.values.coord i).val - 1) ∧ r.P.values.atOrigin i ≠ 1 ∧
        ∃ δ > 0, (routes B).Follows (boxes B) r δ := by
  classical
  obtain ⟨B, v, hT, hu, hB, card, paths⟩ := e.separated_spread x tests a one hx ht i
  obtain ⟨r, fixed, unit, ne⟩ := paths ((routes B).diagram (boxes B)) σ
    (Centre.Routes.endpoints ends) ((routes B).endpoints_spec (boxes B) v ends (hends B v))
  obtain ⟨δ, hδ, follows⟩ := (routes B).uniform (boxes B) (s := l.sectionAtZero)
    (z := fun g : e.Y => g.val) (σ := σ)
  exact ⟨B, v, hT, hu, hB, card, r, fixed, unit, ne, δ, hδ, follows r⟩

end
end SectionConjecture.LogBound.TorusSelection
