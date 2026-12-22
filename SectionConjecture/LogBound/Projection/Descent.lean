import SectionConjecture.LogBound.Projection.Plot

/-!
# Descent of the projected points, Proposition 11.1 (`prop:kummer2`)

Choose a field of coefficients at the original point. Convergence
keeps all sufficiently large centres in the corresponding principal
open. The field is chosen before any centre, or even the sequence.
-/

open Filter SAV CategoryTheory AlgebraicGeometry IntermediateField

namespace SectionConjecture.LogBound.Counterexample.Coordinates

open AV

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}

namespace Prepared

open MvPolynomial

variable (d : c.Prepared u)

/-- Keep one additional regular function nonvanishing at the centre. -/
theorem regular {r : w.chart.R} (hr : completion k p (w.f r) ≠ 0) :
    ∀ᶠ j in atTop, ∃ q : w.chart.R →ₐ[k] ℂ_[p],
      w.chart.point q = G.map (d.model.graph j).val (d.abelian j) ∧ q r ≠ 0 ∧
        ∀ i : c.s, q i = d.model.point j (.inl (.inl i)) := by
  let v (i : c.s) := (i : w.chart.R)
  let a : c.s → (c.s ⊕ c.t) ⊕ Fin n := fun i => .inl (.inl i)
  have hv : Algebra.adjoin k (Set.range v) = ⊤ := by
    have h : Set.range v = (c.s : Set w.chart.R) := by
      ext b
      exact ⟨by rintro ⟨i, rfl⟩; exact i.property, fun hb => ⟨⟨b, hb⟩, rfl⟩⟩
    rw [h, c.gens]
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at hv
  obtain ⟨P, rfl⟩ := hv r
  have hp : aeval (c.input u) (rename a P) ≠ 0 := by
    rw [Approximation.Model.eval_source v a (completion k p) w.f (fun _ => rfl)]
    exact hr
  filter_upwards [d.valid, d.model.principal_open hp] with j hj ho
  obtain ⟨_, g, hg, _, he⟩ := hj
  let q := (d.model.graph j).val.comp g
  have hq : ∀ i : c.s, q i = d.model.point j (a i) := fun i =>
    congrArg (d.model.graph j).val (he i)
  refine ⟨q, ?_, ?_, hq⟩
  · rw [← hg, w.chart.map_point]
  · rw [aeval_rename, show d.model.point j ∘ a = fun i => q (v i) from
      funext (fun i => (hq i).symm)] at ho
    rw [comp_aeval_apply]
    exact ho

theorem coord_mem (π : Projection G p) (j : ℕ) (i : (c.s ⊕ c.t) ⊕ Fin n) :
    d.model.point j i ∈ d.arithmetic π j :=
  (show (adjoin (adjoin π.F (Set.range d.model.centres.base))
    (Set.range (d.model.centres.point j))).restrictScalars π.F ≤ d.arithmetic π j from
      le_sup_right) (subset_adjoin (adjoin π.F (Set.range d.model.centres.base))
        (Set.range (d.model.centres.point j)) ⟨.inl i, rfl⟩)

end Prepared

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

theorem Projector.descends (π : Projector G p) (c : w.Coordinates) :
    ∃ (B : IntermediateField π.F ℂ_[p]) (hB : FiniteDimensional π.F B),
      let π' : Projection G p := { toProjector := π, constants := B, finiteConstants := hB }
      ∀ {a : ℕ} {v : Fin a → PadicAlgCl p} (d : c.Prepared v),
        ∀ᶠ j in atTop, ∃ P : π'.A.Point (d.arithmetic π' j),
          π'.A.map (d.arithmetic π' j).val P = d.projected π' j := by
  obtain ⟨B, r, hf, hr, hb⟩ :=
    π.descent_formula w.chart c.gens ((completion k p).comp w.f)
  refine ⟨B, hf, ?_⟩
  let π' : Projection G p := { toProjector := π, constants := B, finiteConstants := hf }
  dsimp only
  intro a v d
  filter_upwards [d.regular (r := r) hr] with j hj
  obtain ⟨q, he, hq, hi⟩ := hj
  change ∃ P, π.A.map (d.arithmetic π' j).val P =
    π.point (G.map (d.model.graph j).val (d.abelian j))
  rw [← he]
  refine hb q _ hq le_sup_left ?_
  intro i
  rw [hi]
  exact d.coord_mem π' _ _

/-- Fix the coefficients once, before approximation. -/
abbrev Projector.model (π : Projector G p) (c : w.Coordinates) : Projection G p where
  toProjector := π
  constants := (π.descends c).choose
  finiteConstants := (π.descends c).choose_spec.choose

theorem Projector.model_descends (π : Projector G p) (d : c.Prepared u) :
    ∀ᶠ j in atTop, ∃ P : π.A.Point (d.arithmetic (π.model c) j),
      π.A.map (d.arithmetic (π.model c) j).val P = d.projected (π.model c) j :=
  (π.descends c).choose_spec.choose_spec d

end
end SectionConjecture.LogBound.Counterexample.Coordinates
