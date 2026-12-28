import SectionConjecture.LogBound.TorusSelection.SeedSource
import SectionConjecture.LogBound.TorusSelection.HorizontalSeed

/-!
# Every seed has a vertex

Doubt 13 (#3672). The local site enumerates the vertex names `J t` of each seed's
diagram (`Routes.Vertex (E t) (A t) (depth t)`: the endpoints and the nodes of the
subdivided paths), so it needs `∀ t, Nonempty (J t)`. This holds for both kinds of
seed: a seed of a spread has the endpoint `none` of `Option (S.J t)`, and a horizontal
seed (`SeedInput.addHorizontal`, no path) has its one auxiliary endpoint.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {ε : ℝ}

/-- Every seed has a vertex: an endpoint or a node of one of its paths. These are the
vertex names of the seed's diagram in the joint interpolation. -/
def SeedInput.HasVertices (S : SeedInput B ε) : Prop :=
  ∀ t, Nonempty (Routes.Vertex (S.E t) (S.A t) (S.depth t))

/-- The seeds of a spread have the endpoint `none`. -/
theorem SeedSpread.input_hasVertices {σ : k →+* ℂ} (S : SeedSpread B σ) (depth : S.Seed → ℕ)
    (boxes : ∀ t, PathBoxes (S.routes t).path (S.routes t).patches ε (depth t + 2)) :
    (S.input depth boxes).HasVertices :=
  fun t => ⟨Sum.inl (none : Option (S.J t))⟩

/-- A horizontal seed has its auxiliary endpoint; the other seeds keep their vertices. -/
theorem SeedInput.addHorizontal_hasVertices [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] (S : SeedInput B ε) (H : Horizontal B) (hS : S.HasVertices) :
    (S.addHorizontal H).HasVertices
  | none => ⟨Sum.inl ()⟩
  | some t => hS t

end
end SectionConjecture.LogBound.TorusSelection.Coverage
