import SectionConjecture.LogBound.LogComparison.Evaluated
import SectionConjecture.LogBound.TorusExpansion.Extend
import SectionConjecture.LogBound.TorusExpansion.MultipleLimit

/-!
# The logarithmic slots on the completed tower

Trperiod 779–855. Uniform convergence of the multiples permits the
factorial comparison simultaneously at all levels of every local
division of a nearby centre. The actual slots are translated by one.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial
open InverseChart FormalExtension Vertical.Family

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k} (D : FixedField K I)

variable [Fintype σ] {b : Parameters l.T.origin u} {f : l.T.R →ₐ[k] b.Series}
  {r : ℕ} {e : b.J ⊕ Fin P.a ≃ Fin r}
  (A : Law l.sectionAtZero ℂ_[p]) (R : Primitive l.sectionAtZero e)
  (hv : V.Fits B) (hw : Nested W B)

include A in
theorem logged_levels (C : LogComparison.ChartInput f (algebraMap k ℂ_[p]))
    (hs : ∀ i, u i ∈ W.ball.s) :
    ∀ᶠ t : Level W z I in Level.near, ∀ i,
      Evaluates (algebraMap k ℂ_[p]) (t.point ∘ b.coord) (1 + RegularForms.entries R z i)
        (completion k p (input hv hw t.d t.n (.inl (.inr i)))) := by
  have hx := tendsto_generators C.generators (Level.tendsto (z := z) (I := I) hs)
  have he := LogComparison.evaluated A R z C (LocalSeries.logarithm A R C.inverse C.converges)
    hx (Level.multiples_near C.generators hs) Level.point_multiple
  filter_upwards [he] with t ht i
  obtain ⟨a, ha, hz⟩ := t.d.logged t.n
  have h := LogComparison.extend (completion k p) (UniformSpace.Completion.continuous_coe _) ha
  rw [l.φ.W.family.comp] at h
  have h₁ : Evaluates (algebraMap k ℂ_[p]) (t.point ∘ b.coord) 1 1 := by
    simpa only [map_one] using
      (Evaluates.const (ψ := algebraMap k ℂ_[p]) (x := t.point ∘ b.coord) (1 : k))
  have hi := h₁.add (ht _ _ h i)
  cases i with
  | inl j =>
    change Evaluates _ _ _ (completion k p (1 + (dividedTuple W z t.s t.d.center t.n).z j))
    rw [map_add, map_one, hz]
    exact hi
  | inr j =>
    change Evaluates _ _ _ (completion k p (1 + (dividedTuple W z t.s t.d.center t.n).v j))
    rw [map_add, map_one]
    exact hi

end
end SectionConjecture.LogBound.TorusExpansion
