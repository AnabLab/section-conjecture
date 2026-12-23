import SectionConjecture.LogBound.MarkedSamples.Mark

/-!
# One point up to the local comparison in Proposition 12.1

The order of operations is `Affine.marks`, `Mark.closed`, then
`Closed.readings`. The argument of the last theorem allows the
canonical small comparison root to be chosen after lifting the
unmarked branches. It must be chosen before the alternative and offset.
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

/-- Arithmetic data of the chosen closed point. -/
structure Closed (ρ : ℝ) (a : (r.affineGraph E i).model Z.B) where
  Y : Graph.Auxiliary (r.affineGraph E i) Z.B
  sample : Graph.Chosen Y (r.disk i) (r.Nearby E i) (r.allowance i ρ) ρ a
  positive : 0 < ρ
  height : 1 + affineHeight (r.closedTuple E i Z.B sample.s) + Real.log (r.round.k i) ≤
    ρ * (r.round.k i : ℝ) ^ r.window.α

variable [FiniteDimensional f.π.F E] {ρ : ℝ} {a : (r.affineGraph E i).model Z.B}

/-- Add the needed finite list of extra coordinates before the
selection. The point may avoid another hypersurface as well. -/
theorem closed (h : r.Available i ρ) (ha : a ≠ 0) {W : Set ℂ_[p]} (hw : W.Finite) :
    ∃ C : Z.Closed ρ a, W ⊆ C.Y.V := by
  obtain ⟨Y, hY⟩ := Graph.Auxiliary.exists_for (r.affineGraph E i) Z.B hw
  obtain ⟨S,hs⟩ := h.2.2.2 E Y a ha
  exact ⟨⟨Y,S,h.1,hs⟩, hY⟩

namespace Closed

variable {Z} (C : Z.Closed ρ a)
  [Algebra f.π.F C.sample.s.L] [IsScalarTower f.π.F (fixedField f E) C.sample.s.L]

/-- The sole input left here for (12.4) is a compatible comparison
root on each chosen local branch. The density is simultaneous in
every admissible subpower allowance for the degree factor. -/
theorem readings (r₀ : C.sample.R.reps → f.π.A.Point ℂ_[p])
    (hr : ∀ j, T.n • r₀ j = T.n • f.π.A.map (C.sample.X.atBase j) Z.points.r) :
    Nonempty (C.sample.Readings Z.points r₀ (r.degreeFactor E i) (r.round.k i) r.expense) := by
  let : NumberField (fixedField f E) := fixed_numberField E
  obtain ⟨hd,he⟩ := r.affine_degree E i Z.B
  exact C.sample.readings Z.points r₀ C.positive Z.positive hd he Z.translations Z.size hr

end Closed

end Mark

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
