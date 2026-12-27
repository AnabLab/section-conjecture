import SectionConjecture.LogBound.TorusCharts.RoutedSpread

/-!
# The actual values and their presentation

Row G2 of #2098 (part of #2608). `central_lists` needs `V : TorusCharts.Values l.T
(Fin (2 * f.π.a))` and `F : V.Presentation (fun a : e.Y => a.val)`, chosen with the shape and
width before `t₀, δ` (order of choices, #2098 8094826397: "Fix … the open, `T`, the paths, their
fixed charts and the integral format before `t₀, δ`. These fix the choices of `V` and its
presentation"). The actual choices are the values `r.P.values` of the translated chart `r` of
the routes (`Setup.routed_spread`) and its presentation `r.presentation`. Their coordinates are
indexed by `Fin (f.π.a + (model _).dim)`, which equals `Fin (2 * f.π.a)` because the target has
dimension `f.π.a`.

* `Values.reindex`, `Values.Presentation.reindex`: reindexing coordinates.
* `TorusSelection.model_target_dim`, `chartIndex`: the dimension of the target and the index.
* `TorusSelection.actualValues`, `actualPresentation`: `V` and `F` from a translated chart.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts.Values

open SAV AV

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G} {σ τ τ' : Type}

/-- The values with reindexed coordinates. -/
def reindex (V : Values O τ) (e : τ' ≃ τ) : Values O τ' :=
  ⟨V.den, V.regular, V.coord ∘ e⟩

/-- The reindexed presentation. -/
def Presentation.reindex {V : Values O τ} {u : σ → O.R} (F : V.Presentation u) (e : τ' ≃ τ) :
    (V.reindex e).Presentation u where
  formula := ⟨fun j => F.formula.num (e j), fun j => F.formula.den (e j)⟩
  defined x hx j := F.defined x hx (e j)
  solves x hx j := F.solves x hx (e j)

end SectionConjecture.LogBound.TorusCharts.Values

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


omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The target of the projector has dimension `f.π.a`. -/
theorem model_target_dim : (model (Projection.Geometry.target f.π.toProjector)).dim = f.π.a := by
  have h := Projection.Geometry.target_dim f.π.toProjector
  rw [model_dimension] at h
  exact_mod_cast h

/-- The coordinates of the chart are indexed as in `central_lists`. -/
def chartIndex :
    Fin (2 * f.π.a) ≃ Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim) :=
  finCongr (by rw [model_target_dim, two_mul])

variable {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L'] {B : Centre U N K L'}
  {J I H : Type} {D : B.Paths J I H} {σ : k →+* ℂ} {ι : Type} {z : ι → l.T.R}

/-- **The actual values** `V` of `central_lists`: those of the translated chart `r`, indexed
by `Fin (2 * f.π.a)`. -/
def actualValues (r : D.OnCover l.sectionAtZero z σ) : Values l.T (Fin (2 * f.π.a)) :=
  r.P.values.reindex chartIndex

/-- **The actual presentation** `F` of `central_lists`: that of the translated chart `r`. -/
def actualPresentation (r : D.OnCover l.sectionAtZero z σ) : (actualValues r).Presentation z :=
  r.presentation.reindex chartIndex

/-- The actual values are the values of the chart at every point. -/
theorem actualValues_atPoint (r : D.OnCover l.sectionAtZero z σ) {A : Type} [CommRing A]
    [Algebra k A] (q : l.T.R →ₐ[k] A) (hq : IsUnit (q r.P.values.den)) (j : Fin (2 * f.π.a)) :
    (actualValues r).atPoint q hq j = r.P.values.atPoint q hq (chartIndex j) := rfl

end
end SectionConjecture.LogBound.TorusSelection
