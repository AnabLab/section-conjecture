import SectionConjecture.LogBound.SpecializedProjection.Tests

/-!
# Coefficient field and actual graph evaluation

Proposition 12.1 (`prop:two`). The extra field degree is fixed before
the stage, so the translation estimate can absorb it. At a stage the
input entries are exactly those of the unmarked graph.
-/

open SAV Filter Topology

namespace SectionConjecture.LogBound.Counterexample

open AV Vertical Projection.Geometry Coordinates Equations

noncomputable section

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple}

namespace Original.Charts.Multiple.Ring

open IntermediateField

variable {D : s.Ring c} (H : D.Tests)

/-- The finite list of constants which the specialization must preserve. -/
def Tests.over (E : IntermediateField P.F ℂ_[p]) : Prop :=
  ∀ w ∈ H.coeff, algebraMap k ℂ_[p] w ∈ E

/-- Any prescribed initial ground data can be retained. -/
theorem Tests.enlarge [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (E₀ : IntermediateField P.F ℂ_[p]) [FiniteDimensional P.F E₀] :
    ∃ E : IntermediateField P.F ℂ_[p],
      FiniteDimensional P.F E ∧ E₀ ≤ E ∧ H.over E := by
  let W := algebraMap k ℂ_[p] '' (H.coeff : Set k)
  let B := adjoin P.F W
  have : Finite W := (H.coeff.finite_toSet.image _).to_subtype
  have : FiniteDimensional P.F B := by
    apply finiteDimensional_adjoin
    rintro _ ⟨a, _, rfl⟩
    have ha : IsIntegral ℚ (algebraMap k ℂ_[p] a) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) a).map (IsScalarTower.toAlgHom ℚ k ℂ_[p])
    exact ha.tower_top
  refine ⟨E₀ ⊔ B, finiteDimensional_sup _ _, le_sup_left, fun w hw => ?_⟩
  exact (show B ≤ E₀ ⊔ B from le_sup_right) (subset_adjoin P.F W ⟨w, hw, rfl⟩)

theorem Tests.fixed {E E' : IntermediateField P.F ℂ_[p]} (h : H.over E) (he : E ≤ E')
    (V : Subalgebra E' ℂ_[p]) (ψ : V →ₐ[E'] ℂ_[p]) :
    SpecializedProjection.Fixed H.coeff (V.restrictScalars P.F).val.toRingHom
      (ψ.restrictScalars P.F).toRingHom := by
  intro w hw
  let a : E' := ⟨algebraMap k ℂ_[p] w, he (h w hw)⟩
  exact ⟨algebraMap E' V a, rfl, ψ.commutes a⟩

namespace Centre

variable {b : c.Prepared o.I.u} {n : ℕ} (Q : D.Centre b n)

/-- The evaluated graph before choosing an algebraic sample. -/
def ambient : D.S →ₐ[k] ℂ_[p] := (b.model.graph n).val.comp Q.eval

theorem entry (j) : Q.ambient (D.inputSlot j) = b.model.point n j :=
  congrArg (b.model.graph n).val (Graph.Matches.input _ Q.matchInput _ _)

theorem arithmetic :
    down P (l.T.toChart.point (Q.ambient.comp D.projected)) =
      s.M • P.point (G.map (b.model.graph n).val (b.abelian n)) := by
  have h := Q.projected_point
  rw [Chart.map_point] at h
  exact h

end Centre

end Original.Charts.Multiple.Ring

end

end SectionConjecture.LogBound.Counterexample
