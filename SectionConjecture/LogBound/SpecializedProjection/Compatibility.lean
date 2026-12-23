import SectionConjecture.LogBound.SpecializedProjection.Chart

/-!
# Comparing the two specialized projections

Proposition 12.1 (`prop:two`). The arithmetic model contains the marked
point. A local evaluation on the k-chart agreeing on finitely many
functions therefore represents its specialized multiple.
-/

open SAV AlgebraicGeometry CategoryTheory Limits

namespace SectionConjecture.LogBound.Projection.Geometry

open AV Counterexample.Coordinates

attribute [local instance] completedAlgebra pullbackGrpObj

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p}
  {C : Chart (target P)} {R : Type} [CommRing R] [Algebra k R]
  {q : C.R →ₐ[k] R} (D : Arithmetic P C q)

namespace Arithmetic

/-- The arithmetic chart tests needed on the lifted k-algebra. -/
def tests := D.entry '' (D.gens : Set D.chart.R)

theorem finite : D.tests.Finite := D.gens.finite_toSet.image _

/-- Compare the local and arithmetic point by separatedness over an
integral ring containing the arithmetic chart tests. -/
theorem compatible (U : Subalgebra P.F ℂ_[p]) (ψ : U →ₐ[P.F] ℂ_[p])
    (g f : R →ₐ[k] ℂ_[p]) (hg : g '' D.tests ⊆ U)
    (hf : ∀ v ∈ D.tests, ∀ a : U, U.val a = g v → f v = ψ a)
    (z : P.A.Point U) (hz : P.A.map U.val z = down P (C.point (g.comp q))) :
    P.A.map ψ z = down P (C.point (f.comp q)) := by
  obtain ⟨u, hu, eu⟩ := D.agrees g
  obtain ⟨v, hv, ev⟩ := D.agrees f
  have h : u '' (D.gens : Set D.chart.R) ⊆ U := by
    rintro _ ⟨a, ha, rfl⟩
    exact hg ⟨D.entry a, ⟨a, ha, rfl⟩, (hu _).symm⟩
  let t := u.codRestrict U (Equations.chart_range u D.spans h)
  let y : P.A.Point D.chart.R := Additive.ofMul D.chart.inclusion
  have hy : z = P.A.map t y := by
    apply Equations.injective P.A U
    rw [hz, ← P.A.map_comp]
    exact eu.symm
  have he : v = ψ.comp t := by
    apply AlgHom.ext_of_adjoin_eq_top D.spans
    intro a ha
    exact (hv _).trans (hf _ ⟨a, ha, rfl⟩ (t a) (hu a))
  rw [hy, ← P.A.map_comp, ← he]
  exact ev

end Arithmetic
end

end SectionConjecture.LogBound.Projection.Geometry
