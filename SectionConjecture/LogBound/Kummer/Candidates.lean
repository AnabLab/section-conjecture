import SectionConjecture.LogBound.Kummer.FixedImage
import SectionConjecture.LogBound.Kummer.GraphIndex
import SectionConjecture.LogBound.Projection.Descent

/-!
# Combining the projection list and the Kummer estimates

This part of Proposition 11.1 (`prop:kummer2`) takes a finite list of
arithmetic models, with the rational theorems over their fixed fields
of definition. At the moving centres only the geometric specialization,
faithful evaluation and a normalized length estimate are needed.
-/

open SAV Filter TauCeti

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared

open Kummer Kummer.Two Approximation

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  (d : c.Prepared u)

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- The geometric conditions and the estimate (11.2) at one centre. -/
structure Eligible (π : Projection G p)
    (E : Order (absolute (K := ℂ_[p]) π.A)) (j t a : ℕ) : Prop where
  bounded : d.BoundedAt π.a j
  faithful : (E.overField (d.arithmetic π j)).Faithful (d.projected π j)
  height : (E.overField (d.arithmetic π j)).HeightBound (d.projected π j) t a

/-- The constants governing the rational action do not depend on j. -/
def Candidates : Prop :=
  ∃ (N t : ℕ) (π : Fin N → Projector G p)
    (E : ∀ i, Order (absolute (K := ℂ_[p]) (π i).A)) (a : ℕ → ℕ),
    (∀ i, FixedImage (E i)) ∧ d.SmallIndex a ∧
      ∀ᶠ j in atTop, ∃ i, d.Eligible ((π i).model c) (E i) j t (a j)

variable {d}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
lemma SmallIndex.pick {ι : Type} [Finite ι] {b : ι → ℕ → ℕ}
    (h : ∀ i, d.SmallIndex (b i)) (i : ℕ → ι) :
    d.SmallIndex (fun j => b (i j) j) := by
  intro ε hε
  filter_upwards [eventually_all.mpr (fun i => h i ε hε)] with j hj
  exact hj (i j)

theorem Candidates.bounds (h : d.Candidates) : d.Bounds := by
  classical
  obtain ⟨N, t, π₀, E, a, he, ha, h⟩ := h
  let π (i : Fin N) := (π₀ i).model c
  choose b c₀ D hb using fun i => (he i).estimates
  let P (j : ℕ) (i : Fin N) := d.Eligible (π i) (E i) j t (a j)
  obtain ⟨_, i₀, _⟩ := h.exists
  let pick (j : ℕ) : Fin N := if e : ∃ i, P j i then e.choose else i₀
  have hp : ∀ᶠ j in atTop, P j (pick j) := by
    filter_upwards [h] with j hj
    change ∃ i, P j i at hj
    simpa only [pick, hj, dite_true] using hj.choose_spec
  have h₁ (i) := (d.smallIndex_const (b i)).add (d.small_projectionCost (π i))
  have h₂ (i) := (d.smallIndex_const (c₀ i)).add ((d.small_projectionCost (π i)).mul_const (D i))
  refine ⟨N, t, π, a, _, _, ha, SmallIndex.pick h₁ pick, SmallIndex.pick h₂ pick, ?_⟩
  filter_upwards [hp, eventually_all.mpr (fun i => (π₀ i).model_descends d)] with j hj hd
  let i := pick j
  obtain ⟨hs, hr⟩ := hb i _ _ (d.powerIndex (π i) j)
  have hmodel : d.ModelAt (π i) j := ⟨hj.bounded, hd i⟩
  have hf : ∀ g, action (π i).A (d.arithmetic (π i) j) g (d.projected (π i) j) =
      d.projected (π i) j := by
    obtain ⟨x, hx⟩ := hmodel.descent
    rw [← hx]
    exact action_base _ _ _
  exact ⟨i, hmodel, fun l => PowAPI.surj (π i).A ℂ_[p]
    (pow_pos (by decide : 0 < 2) l) _, hs, (E i).overField _, hj.faithful, hj.height, hr _ hf⟩

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared
