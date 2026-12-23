import SectionConjecture.LogBound.SpecializedProjection.Restriction
import SectionConjecture.LogBound.Equations.Chart
import SectionConjecture.LogBound.Markings.PointField

/-!
# Arithmetic chart of the projected point

In Proposition 12.1 (`prop:two`) the small lift is taken in a chart
over k. Spread a chart of its arithmetic image to the same open, so
that the two evaluations can be compared on finitely many functions.
-/

open SAV AlgebraicGeometry CategoryTheory Limits

namespace SectionConjecture.LogBound.Projection.Geometry

open AV Counterexample.Coordinates

attribute [local instance] completedAlgebra pullbackGrpObj

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p)
  {L : Type} [Field L] [Algebra k L] {S V : Subalgebra k L}

/-- The arithmetic chart and its coordinate functions on the common open. -/
structure Arithmetic (C : Chart (target P)) {R : Type} [CommRing R]
    [Algebra k R] (q : C.R →ₐ[k] R) where
  chart : Chart P.A
  gens : Finset chart.R
  spans : Algebra.adjoin P.F (gens : Set chart.R) = ⊤
  entry : chart.R → R
  agrees : ∀ g : R →ₐ[k] ℂ_[p], ∃ a : chart.R →ₐ[P.F] ℂ_[p],
    (∀ r, a r = g (entry r)) ∧ chart.point a = down P (C.point (g.comp q))

/-- Retain finitely many additional functions of the initial tuple.
Their chart factors the projected point at every new evaluation. -/
theorem arithmetic_chart (T : IntermediateField k L) (hi : S ≤ T.toSubalgebra)
    (C : Chart (target P)) (q : C.R →ₐ[k] S) :
    ∃ W : Set L, W.Finite ∧ W ⊆ T ∧
      ∀ (V : Subalgebra k L) (h : S ≤ V), W ⊆ V →
        Nonempty (Arithmetic P C ((Subalgebra.inclusion h).comp q)) := by
  let : Algebra P.F k := P.incl.toAlgebra
  let : Algebra P.F L := ((algebraMap k L).comp P.incl).toAlgebra
  let : Algebra P.F T := ((algebraMap k T).comp P.incl).toAlgebra
  have : IsScalarTower P.F k L := .of_algebraMap_eq' rfl
  let z : C.R →ₐ[k] T := (Subalgebra.inclusion hi).comp q
  let a := atRing P (R := T) rfl (C.point z)
  obtain ⟨c⟩ := Marking.Coordinates.exists_for a
  let i : T →ₐ[P.F] L := { T.val.toRingHom with commutes' := fun _ => rfl }
  refine ⟨i '' c.entries, c.finite.image _, ?_, ?_⟩
  · rintro _ ⟨u, _, rfl⟩
    exact u.property
  intro V h hv
  let B := V.restrictScalars P.F
  let : Algebra P.F V := ((algebraMap k V).comp P.incl).toAlgebra
  let j : V →ₐ[P.F] L := { V.val.toRingHom with commutes' := fun _ => rfl }
  let f := i.comp c.f
  have hm : f '' (c.s : Set c.C.R) ⊆ B := by
    rintro _ ⟨u, hu, rfl⟩
    exact hv ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  let v : c.C.R →ₐ[P.F] V := f.codRestrict B (Equations.chart_range f c.spans hm)
  let y : P.A.Point c.C.R := Additive.ofMul c.C.inclusion
  let x : (target P).Point C.R := Additive.ofMul C.inclusion
  let t := (Subalgebra.inclusion h).comp q
  have he : P.A.map v y = atRing P (R := V) rfl ((target P).map t x) := by
    have hj : Function.Injective (P.A.map j) := Equations.injective P.A B
    apply hj
    rw [← P.A.map_comp, atRing_map P rfl rfl V.val j rfl, ← (target P).map_comp]
    change P.A.map (i.comp c.f) y = atRing P rfl ((target P).map (T.val.comp z) x)
    rw [P.A.map_comp, (target P).map_comp, ← atRing_map P rfl rfl T.val i rfl]
    exact congrArg (P.A.map i) c.point
  refine ⟨⟨c.C, c.s, c.spans, v, ?_⟩⟩
  intro g
  let g' : V →ₐ[P.F] ℂ_[p] := { g.toRingHom with
    commutes' := fun w => (g.commutes (P.incl w)).trans (P.compatible w) }
  refine ⟨g'.comp v, fun _ => rfl, ?_⟩
  change P.A.map (g'.comp v) y = down P ((target P).map (g.comp t) x)
  rw [P.A.map_comp, he, atRing_map P rfl (RingHom.ext P.compatible) g g' rfl,
    atRing_completed, ← (target P).map_comp]

end

end SectionConjecture.LogBound.Projection.Geometry
