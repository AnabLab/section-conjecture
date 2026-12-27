import SectionConjecture.LogBound.TorusCharts.EndpointPolynomials
import SectionConjecture.LogBound.TorusCharts.SeparatedCentre

/-!
# Interpolation after choosing the centre

In `trmark.tex`, lines 163–186, the chosen centre determines the punctured line.
The path family can then be supplied by `LegendreBlock.Common.exists_auxiliary_routes`.
This order allows the punctures and the subdivision to depend on the centre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV AV Vertical TorusCharts TorusCharts.Centre MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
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

set_option maxHeartbeats 400000 in
/-- After selecting the separated centre and its reading, subdivide any finite family of
its punctured-line paths and interpolate their vertices on one translated chart. The limiting
endpoints are the constants `0` and `1`, and one positive slack works on all lifts. -/
theorem Setup.routed_spread_at_centre (e : Setup l) (a : U.At 0)
    (one : ∀ i, evaluate a.χ (U.t.values 0) (U.z i) = 1)
    (hx : ∀ i, IsAlgebraic K (x i)) (ht : tests.Finite) (i : _) :
    ∃ (B : Centre U (2 * p) K L) (v : GenericData.Reading ρ x (baseMap x B) B.M.e tests),
      B.T ≠ 0 ∧ IsUnit ((B.chart.y i).val - 1) ∧
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      ∀ {A : Type} [Finite A] (C : PuncturedLineData B.ring) (hc : C.cusp),
        C.aux = 1 → ∀ (σ : k →+* ℂ) {w : ℂ} {target : A → Unit}
        (P : (LineData.ofPunctured (B := B) C hc).Paths σ w target) {ε : ℝ},
        0 < ε →
        let routes := P.routes
        ∃ (M : ℕ) (boxes : PathBoxes routes.path routes.patches ε (M + 2))
          (r : (routes.diagram boxes).OnCover l.sectionAtZero (fun g : e.Y => g.val) σ),
          (∀ q : Option Unit,
            r.w (.inl q) = v.atMap (RingHom.id _) (LineData.cuspAux q) ∧
            r.w (.inl q) = q.elim 0 (fun _ ↦ 1)) ∧
          IsUnit ((r.P.values.coord i).val - 1) ∧ r.P.values.atOrigin i ≠ 1 ∧
          ∃ δ > 0, routes.Follows boxes r δ := by
  classical
  obtain ⟨B, v, hT, hu, hB, hcard, interpolate⟩ := e.separated_spread x tests a one hx ht i
  refine ⟨B, v, hT, hu, hB, hcard, ?_⟩
  intro A _ C hc haux σ w target P ε hε
  let : Fintype A := Fintype.ofFinite A
  let : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  let routes := P.routes
  obtain ⟨M, ⟨boxes⟩⟩ := PathBoxes.exists_boxes routes.cont routes.cover hε
  let ends : Option Unit → MvPolynomial I R := LineData.cuspAux
  have hends (q : Option Unit) : eval₂Hom (baseMap x B) v.coord (ends q) = routes.fixed q :=
    LineData.endpoints_punctured (B := B) C hc haux v P q
  obtain ⟨r, hr, hunit, hne⟩ := interpolate (routes.diagram boxes) σ
    (Routes.endpoints ends) (routes.endpoints_spec boxes v ends hends)
  obtain ⟨δ, hδ, follows⟩ := routes.uniform boxes (s := l.sectionAtZero)
    (z := fun g : e.Y => g.val) (σ := σ)
  refine ⟨M, boxes, r, ?_, hunit, hne, δ, hδ, follows r⟩
  intro q
  have hq : Sum.inl q ∉ (routes.diagram boxes).move := by
    rintro ⟨j, hj⟩
    cases hj
  have he : r.w (.inl q) = v.atMap (RingHom.id _) (ends q) := hr _ hq
  exact ⟨he, he.trans (by cases q <;> simp [ends, LineData.cuspAux])⟩

end
end SectionConjecture.LogBound.TorusSelection
