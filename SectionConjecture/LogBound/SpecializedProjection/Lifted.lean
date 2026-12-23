import SectionConjecture.LogBound.SpecializedProjection.Constants
import SectionConjecture.LogBound.SpecializedProjection.Uniform
import SectionConjecture.LogBound.MarkedSamples.Proximity

/-!
# Lifting every selected representative to the geometric chart

Proposition 12.1 (`prop:two`). Enlarge the auxiliary algebra before
taking the sample, leaving the affine degree and the conditioning
cost unchanged. Then recover one common projection per representative
before choosing a request or an alternative.
-/

open SAV IntermediateField Filter
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages

open AV Marking AffinePackets Fibres

noncomputable section

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}

open Projection.Geometry

namespace Mark

variable {i : ℕ} {T : Tower} [NeZero T.n] {Z : r.Mark E i s.M T}
  {ρ : ℝ} {a : (r.affineGraph E i).model Z.B} {C : Z.Closed ρ a}

/-- One k-evaluation for each selected branch. It gives the actual
input coordinates and the multiple of the marked point on that branch. -/
structure Lifted (D : s.Ring c) (C : Z.Closed ρ a) where
  eval : C.sample.R.reps → D.S →ₐ[k] ℂ_[p]
  input : ∀ j v, eval j (D.inputSlot v) = C.sample.X.ground j (r.entry E i (.inl v))
  multiple : ∀ j, T.n • f.π.A.map (C.sample.X.atBase j) Z.points.r =
    down f.π.toProjector (l.T.toChart.point ((eval j).comp D.projected))

theorem Lifted.close (h : Lifted D C) (j : C.sample.R.reps) :
    D.gap (h.eval j) ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + r.window.γ / 8))) := by
  have he : h.eval j ∘ D.inputSlot = fun v => C.sample.X.ground j (r.entry E i (.inl v)) :=
    funext (h.input j)
  rw [Original.Charts.Multiple.Ring.gap, he]
  exact C.sample.branch j

private def below {F K : Type} [Field F] [Field K] [Algebra F K]
    {L : IntermediateField F K} {V : Subalgebra L K}
    (u : V →ₐ[L] K) : V.restrictScalars F →ₐ[F] K :=
  u.restrictScalars F

/-- All representatives extend to the chart using just the arithmetic
data recorded in the auxiliary algebra. -/
theorem lift (H : D.Tests) (hH : H.over E) (Q : D.Centre b (r.round.index i))
    (hQ : Q.ambient '' (H.values : Set D.S) ⊆ C.Y.V) : Nonempty (Lifted D C) := by
  let z := T.n • f.π.A.map C.Y.original Z.points.r
  have hz : f.π.A.map C.Y.down.val z =
      down f.π.toProjector (l.T.toChart.point (Q.ambient.comp D.projected)) := by
    have hy : C.Y.down.val.comp C.Y.original = ((r.affineGraph E i).down Z.B).val := rfl
    unfold z
    rw [map_nsmul, ← f.π.A.map_comp, hy, Z.points.division, Z.projected, Q.arithmetic]
    rfl
  have he : E ≤ fixedField f E := le_sup_left
  choose g hg hp using fun j => H.apply C.Y.down (below (C.sample.X.eval j))
    (H.fixed hH he C.Y.V (C.sample.X.eval j)) Q.ambient hQ z hz
  refine ⟨⟨g, ?_, ?_⟩⟩
  · intro j v
    exact hg j v (Subalgebra.inclusion C.Y.incl (r.entry E i (.inl v))) (Q.entry v).symm
  · intro j
    rw [← hp]
    unfold z
    rw [map_nsmul, ← f.π.A.map_comp]
    rfl

/-- Choose the extra functions before the closed point and its
markings. A further nonvanishing condition can still be imposed. -/
theorem closed_lift [FiniteDimensional f.π.F E] (H : D.Tests) (hH : H.over E)
    (Q : D.Centre b (r.round.index i)) (h : r.Available i ρ) (ha : a ≠ 0)
    {W : Set ℂ_[p]} (hw : W.Finite) :
    ∃ C : Z.Closed ρ a, W ⊆ C.Y.V ∧ Nonempty (Lifted D C) := by
  obtain ⟨C, hC⟩ := Z.closed h ha (hw.union (H.values.finite_toSet.image Q.ambient))
  exact ⟨C, Set.subset_union_left.trans hC, lift H hH Q (Set.subset_union_right.trans hC)⟩

end Mark


end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
