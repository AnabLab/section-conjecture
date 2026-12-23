import SectionConjecture.LogBound.MarkedSamples.Closed

/-!
# The height and distance to the same arithmetic tuple

Equation (11.1) on every embedding counted in (12.3) for each
alternative and offset. This includes the abelian, logarithmic and
additional vector coordinates, before the division lifts.
-/

open OAI.NumberTheory.Transcendence.Arith (affineHeight)
open SAV IntermediateField Filter
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages

open AV Marking AffinePackets Fibres

noncomputable section

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u} {f : b.Fixed} {C₁ : ℕ} (r : Stages f C₁)
  (E : IntermediateField f.π.F ℂ_[p])

namespace Mark

variable {r E} {i M : ℕ} {T : Tower} [NeZero T.n] (Z : r.Mark E i M T)

namespace Closed

variable {Z} {ρ : ℝ} {a : (r.affineGraph E i).model Z.B}
  (C : Z.Closed ρ a)
  [Algebra f.π.F C.sample.s.L] [IsScalarTower f.π.F (fixedField f E) C.sample.s.L]

/-- The point in the height estimate is also the point in the
distance estimate, independently of the marked division on top. -/
theorem scaled {r₀ : C.sample.R.reps → f.π.A.Point ℂ_[p]}
    (U : C.sample.Readings Z.points r₀ (r.degreeFactor E i) (r.round.k i) r.expense)
    {w ν} {τ : C.sample.s.L →+* ℂ_[p]} (hτ : τ ∈ U.event w ν) :
    let v := r.closedTuple E i Z.B C.sample.s
    1 + affineHeight v + Real.log (r.round.k i) ≤ ρ * (r.round.k i : ℝ) ^ r.window.α ∧
      dist (τ ∘ v) (c.input u) ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + r.window.γ / 8))) := by
  intro v
  obtain ⟨j, _, _, _, _, hg, _⟩ := U.realizes w ν τ hτ
  have he : τ ∘ v = fun k => C.sample.X.ground j (r.entry E i (.inl k)) :=
    funext fun k => hg (r.entry E i (.inl k))
  rw [he]
  exact ⟨C.height, C.sample.branch j⟩

end Closed

end Mark

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
