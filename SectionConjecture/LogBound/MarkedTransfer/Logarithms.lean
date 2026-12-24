import SectionConjecture.LogBound.MarkedTransfer.Model

/-!
# One coefficient list before all ring enlargements

Apply the uniqueness assertion of Lemma 12.2 on the initial
model. Both undivided logarithm entries have to be retained.
-/

namespace SectionConjecture.LogBound.MarkedTransfer

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  (H : D.ListOnOpen z α K e)

/-- Coefficients chosen using the small model work on every
enlargement. The guard still belongs to the original input
algebra. There is no quantification over those enlargements
inside the choice of a field. -/
theorem logarithms [Finite ρ] :
    ∃ W : Finset k, ∀ (D' : s.Ring c), D.S ≤ D'.S →
      ∀ (ψ : k →+* ℂ_[p]), (∀ a ∈ W, ψ a = algebraMap k ℂ_[p] a) →
      ∀ (f : D'.S →ₐ[k] k) (g : D'.S →ₐ[k] ℂ_[p]), D'.restrict g H.avoid ≠ 0 →
        (∀ b, ψ (f (D'.inputSlot b)) = g (D'.inputSlot b)) →
          (∀ i, ψ ((D'.evaluate f z).z i) = (D'.evaluate g z).z i) ∧
          (∀ i, ψ ((D'.evaluate f z).v i) = (D'.evaluate g z).v i) := by
  classical
  let t := Set.range (D.z ∘ z) ∪ Set.range D.v
  have ht : t.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨W, hW⟩ := model H ht.toFinset
  refine ⟨W, fun D' hi ψ hw f g hg h => ?_⟩
  let e := Subalgebra.inclusion hi
  have he := hW ψ hw (f.comp e) (g.comp e) hg h
  exact ⟨fun i => he (D.z (z i)) (ht.mem_toFinset.mpr (.inl (Set.mem_range_self i))),
    fun i => he (D.v i) (ht.mem_toFinset.mpr (.inr (Set.mem_range_self i)))⟩

end
end SectionConjecture.LogBound.MarkedTransfer
