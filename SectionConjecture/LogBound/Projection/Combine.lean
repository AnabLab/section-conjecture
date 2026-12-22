import SectionConjecture.LogBound.Kummer.Candidates
import SectionConjecture.LogBound.Projection.Dimension
import SectionConjecture.LogBound.Projection.Fixed

/-!
# Assembly of the projection choices of Proposition 11.1 (`prop:kummer2`)

Both the finite list and all its coefficient fields are fixed before
choosing an index. The intermediary statement `Heights` needs a
normalized length estimate only for points on the actual sequence.
-/

open Filter SAV

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared

open AV Kummer Kummer.Two FixedField
open SectionConjecture.LogBound.Projection (Form integral)

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  (d : c.Prepared u)

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- The height information required for an arbitrary fixed list of
morphisms into number field targets. -/
def Heights : Prop :=
  ∀ (r : ℕ) (π : Fin r → Projector G p), ∃ (t : ℕ) (a : ℕ → ℕ),
    d.SmallIndex a ∧ ∀ᶠ j in atTop, ∀ i,
      ((integral (π i).A ℂ_[p]).overField (d.arithmetic ((π i).model c) j)).HeightBound
        (d.projected ((π i).model c) j) t (a j)

private lemma chosen_at {A : AbVar k} (M : Form A p)
    (q : LogBound.Projection.Map G A ℂ_[p]) (j : ℕ)
    (hr : q.Recovers (G.map (d.model.graph j).val (d.abelian j)))
    (hg : LogBound.Projection.Generates (q.point (G.map (d.model.graph j).val (d.abelian j)))) :
    d.BoundedAt (M.compose q).a j ∧
    ((integral M.target.A ℂ_[p]).overField (d.arithmetic ((M.compose q).model c) j)).Faithful
      (d.projected ((M.compose q).model c) j) := by
  obtain ⟨f, N, hf, hn, he⟩ := hr
  exact ⟨boundedAt hn hf M.dimension.le he, M.faithful hg⟩

variable [IsAlgClosed k]

/-- From the fixed rational theorems, field models and (11.2) to
the hypotheses of the integral bounds. -/
theorem candidates_of_heights (hi : IntegralEndomorphisms) (hs : FaltingsSemisimplicity)
    (hc : FaltingsCommutant) (hb : Bogomolov)
    (models : ∀ A : AbVar k, Nonempty (Form A p)) (hh : d.Heights) : d.Candidates := by
  classical
  let M (A : AbVar k) := Classical.choice (models A)
  obtain ⟨r, A, q, hq⟩ := LogBound.Projection.cover_of_cuts
    (fun B => (M B).hasCuts hi hs hc) G
  let π := fun i => (M (A i)).compose (q i)
  obtain ⟨t, a, ha, hh⟩ := hh r π
  refine ⟨r, t, π, fun i => integral (π i).A ℂ_[p], a,
    fun i => (M (A i)).fixed hs hc hb, ha, ?_⟩
  filter_upwards [hh] with j hj
  obtain ⟨i, hr, hg⟩ := hq (G.map (d.model.graph j).val (d.abelian j))
  obtain ⟨hd, hf⟩ := d.chosen_at (M (A i)) (q i) j hr hg
  exact ⟨i, hd, hf, hj i⟩

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared
