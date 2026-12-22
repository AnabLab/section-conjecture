import SectionConjecture.LogBound.Counterexample
import SectionConjecture.LogBound.Packets
import SectionConjecture.AbelianVarieties.Coordinates
import SectionConjecture.AbelianVarieties.Transcendence

/-!
# Applying §11 to a counterexample

The generating sets are fixed before any extra coordinates are added.
In particular the logarithm on the universal vector extension may be
included before the approximation is chosen, without claiming those
extra coordinates belong to the original joint field.
-/

open Filter SAV

namespace SectionConjecture.LogBound.Counterexample

open AV Approximation

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  (w : Counterexample G U m y)

/-- Chosen algebraic coordinates for (10.1) (`eq:counter`). -/
structure Coordinates where
  s : Finset w.chart.R
  t : Finset w.origin.R
  gens : Algebra.adjoin k (s : Set w.chart.R) = ⊤
  genlog : Algebra.adjoin k (t : Set w.origin.R) = ⊤

theorem coordinates_exist : Nonempty w.Coordinates := by
  obtain ⟨s, hs⟩ := w.chart.generators
  obtain ⟨t, ht⟩ := w.origin.toChart.generators
  exact ⟨⟨s, t, hs, ht⟩⟩

variable {w}

namespace Coordinates

variable (c : w.Coordinates)

/-- The finite tuple of the point and its logarithm. -/
def tuple : c.s ⊕ c.t → PadicAlgCl p :=
  Sum.elim (fun i => w.f i) (fun i => w.z i)

theorem field_eq :
    IntermediateField.adjoin k (Set.range c.tuple) = jointField w.f w.z := by
  rw [jointField_eq_of_generators w.f w.log c.gens c.genlog, tuple, Set.Sum.elim_range,
    Set.image_eq_range, Set.image_eq_range]
  rfl

theorem small : Algebra.trdeg k (IntermediateField.adjoin k (Set.range c.tuple)) <
    (m : Cardinal) := by rw [c.field_eq]; exact w.small

variable {n : ℕ} (u : Fin n → PadicAlgCl p)

/-- The inclusion used for the analytic approximation. -/
def input : (c.s ⊕ c.t) ⊕ Fin n → ℂ_[p] :=
  algebraMap (PadicAlgCl p) ℂ_[p] ∘ Sum.elim c.tuple u

theorem input_local (i) :
    c.input u i ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p]) := ⟨_, rfl⟩

/-- The initial embedding of k followed by the inclusion into its completion. -/
abbrev completedAlgebra (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
    [Algebra k (PadicAlgCl p)] : Algebra k ℂ_[p] :=
  ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap k (PadicAlgCl p))).toAlgebra

attribute [local instance] completedAlgebra

def completion (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [Algebra k (PadicAlgCl p)] :
    PadicAlgCl p →ₐ[k] ℂ_[p] := ⟨algebraMap (PadicAlgCl p) ℂ_[p], fun _ => rfl⟩

/-- Prepared data on a single sequence. Specialization uses the graph
over k. Kummer theory must use its number-field model before extending
the constants. -/
structure Prepared where
  model : Model k (c.input u)
  packets : model.centres.Packets
  abelian : ∀ j, G.Point (model.graph j)
  valid : ∀ᶠ j in atTop, image (abelian j) ∈ U ∧
    ∃ g : w.chart.R →ₐ[k] model.graph j, w.chart.point g = abelian j ∧
      RingHom.ker w.f ≤ RingHom.ker g ∧ ∀ i : c.s, g i = model.coord j (.inl (.inl i))

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- Preparation of the centres and packet counts using only the
ball-to-cover implication from the preprint. -/
theorem prepare (hs : Inputs.SplitSheets.FromBall) : Nonempty (c.Prepared u) := by
  obtain ⟨M⟩ := model_nonempty k (c.input u)
  have hv : Algebra.adjoin k (Set.range (fun i : c.s => (i : w.chart.R))) = ⊤ := by
    have hr : Set.range (fun i : c.s => (i : w.chart.R)) = (c.s : Set w.chart.R) := by
      ext r
      exact ⟨by rintro ⟨i, rfl⟩; exact i.property, fun h => ⟨⟨r, h⟩, rfl⟩⟩
    rw [hr, c.gens]
  have hf : image (w.chart.point w.f) ∈ U := w.point.symm ▸ w.mem
  have ht := M.on_locus (fun i : c.s => (i : w.chart.R)) (fun i => .inl (.inl i))
    (completion k p) w.f w.locallyClosed hf hv (fun _ => rfl)
  classical
  let P (j : ℕ) (g : w.chart.R →ₐ[k] M.graph j) := image (w.chart.point g) ∈ U ∧
    RingHom.ker w.f ≤ RingHom.ker g ∧ ∀ i : c.s, g i = M.coord j (.inl (.inl i))
  let b (j : ℕ) : G.Point (M.graph j) :=
    if h : ∃ g, P j g then w.chart.point h.choose else 0
  refine ⟨⟨M, M.packets hs (c.input_local u), b, ?_⟩⟩
  filter_upwards [ht] with j hj
  have hj' : ∃ g, P j g := hj
  have he : b j = w.chart.point hj'.choose := dite_eq_left hj'
  rw [he]
  exact ⟨hj'.choose_spec.1, hj'.choose, rfl, hj'.choose_spec.2⟩

end Coordinates
end
end SectionConjecture.LogBound.Counterexample
