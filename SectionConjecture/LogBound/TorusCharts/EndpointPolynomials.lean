import SectionConjecture.LogBound.TorusCharts.AuxiliaryRoutes
import SectionConjecture.LogBound.TorusCharts.GenericTests

/-!
# The endpoint polynomials of the routes

Row A4 of #2098 (part of #2719): `marking_spread` and `separated_spread` ask for polynomials
`w : J → MvPolynomial I R` in the generic coordinates whose reading at every lift is the
prescribed endpoint of the path diagram (trmark 175–186: "The endpoint sections are literal
expressions in the chosen regular coordinates"). In the diagram of a `Routes` the prescribed
endpoints are the ring elements `d.fixed e`. So any polynomials that read as these elements
work. On the punctured line of OAI's `PuncturedLineData` with the auxiliary section `1` (the
line of the seeds, #2967), the endpoints are the cusp `0` and `1`, and the polynomials are
constants.

* `GenericData.Reading.atMap_eq`: the reading is evaluation in the model, followed by the map.
* `Routes.endpoints`, `Routes.endpoints_spec`: the endpoint polynomials of the diagram from
  polynomials reading as the fixed endpoints.
* `LineData.cuspAux`, `LineData.endpoints_punctured`: the constant endpoint polynomials on the
  punctured line.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence MvPolynomial

namespace SectionConjecture.LogBound.TorusCharts.GenericData.Reading

variable {R K Ω I B : Type} [CommRing R] [Field K] [Field Ω] [Algebra K Ω]
    {ρ : R →+* K} {x : I → Ω} [CommRing B] {base : R →+* B}
    {e : B →+* markingField K x} {tests : Set (MvPolynomial I R)}
    (v : Reading ρ x base e tests)

/-- The reading after a map is evaluation in the model, followed by the map. -/
theorem atMap_eq {D : Type} [CommRing D] (ψ : B →+* D) (f : MvPolynomial I R) :
    v.atMap ψ f = ψ (eval₂Hom base v.coord f) := rfl

end SectionConjecture.LogBound.TorusCharts.GenericData.Reading

namespace SectionConjecture.LogBound.TorusCharts.Centre

noncomputable section

open Vertical AV

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L}

namespace Routes

variable {E A Q : Type} (d : B.Routes E A Q) {m : ℕ} {ε : ℝ}
  (b : PathBoxes d.path d.patches ε (m + 2))
  {R Ω I : Type} [CommRing R] [Field Ω] [Algebra K Ω] {ρ : R →+* K} {x : I → Ω}
  {base : R →+* B.ring} {e : B.ring →+* GenericData.markingField K x}
  {tests : Set (MvPolynomial I R)}

/-- **The endpoint polynomials of the diagram**: `p e` at the prescribed endpoint `e`, and `0`
at the interpolated vertices, where they are not read. -/
def endpoints (p : E → MvPolynomial I R) : Vertex E A m → MvPolynomial I R :=
  Sum.elim p 0

/-- The endpoint polynomials read as the prescribed endpoints at every lift, the hypothesis
`hw` of `marking_spread`, as soon as each `p e` reads as `d.fixed e` in the model. -/
theorem endpoints_spec (v : GenericData.Reading ρ x base e tests) (p : E → MvPolynomial I R)
    (hp : ∀ e, eval₂Hom base v.coord (p e) = d.fixed e) :
    ∀ z : B.Fibre, ∀ j ∉ (d.diagram b).move,
      v.atMap z.toRingHom (endpoints (A := A) (m := m) p j) = (d.diagram b).fixed z j := by
  intro z j hj
  cases j with
  | inl e => exact congrArg z.toRingHom (hp e)
  | inr q => exact (hj ⟨q, rfl⟩).elim

end Routes

namespace LineData

variable {R Ω I : Type} [CommRing R] [Field Ω] [Algebra K Ω] {ρ : R →+* K} {x : I → Ω}
  {base : R →+* B.ring} {e : B.ring →+* GenericData.markingField K x}
  {tests : Set (MvPolynomial I R)}

/-- The constant endpoint polynomials: `0` at the base point and `1` at the auxiliary point. -/
def cuspAux : Option Unit → MvPolynomial I R := fun o => o.elim 0 fun _ => 1

/-- **The endpoint polynomials on the punctured line** with the cusp at `0` and the auxiliary
section `1` read as the fixed endpoints of its routes. -/
theorem endpoints_punctured (C : PeriodBounds.MarkedSystems.PuncturedLineData B.ring)
    (hc : C.cusp) (haux : C.aux = 1) (v : GenericData.Reading ρ x base e tests) {A : Type}
    {target : A → Unit} {σ : k →+* ℂ} {c : ℂ} [Finite C.holes]
    (P : (ofPunctured C hc).Paths σ c target) :
    ∀ e', eval₂Hom base v.coord (cuspAux e') = P.routes.fixed e' := by
  rintro (_ | _)
  · simp [cuspAux, Paths.routes, ofPunctured]
  · simp [cuspAux, Paths.routes, ofPunctured, haux]

end LineData

end

end SectionConjecture.LogBound.TorusCharts.Centre
