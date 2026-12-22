import SectionConjecture.LogBound.Kummer.Action

/-!
# Adding the three index costs

This isolates the geometric and representation-theoretic estimates of
Proposition 11.1 (`prop:kummer2`) from the inference of Kummer coverage.
-/

open SAV Filter

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared

open Kummer

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  (d : c.Prepared u)

/-- The three independent input estimates on a projected arithmetic graph. -/
structure BoundsAt (π : Projection G p) (j a b r : ℕ) : Prop extends d.ModelAt π j where
  divides : ∀ l : ℕ, ∃ Q : π.A.Point ℂ_[p], (2 ^ l : ℕ) • Q = d.projected π j
  scalars : Scalars (action π.A (d.arithmetic π j)) b
  order : ∃ E : Order (action π.A (d.arithmetic π j)), E.Faithful (d.projected π j) ∧
    E.IndexBound (d.projected π j) a ∧ E.RowBound (d.projected π j) r

/-- One choice from a fixed finite list at each sufficiently large
index. All three estimates have subpower cost. -/
def Bounds : Prop :=
  ∃ (N : ℕ) (π : Fin N → Projection G p) (a b r : ℕ → ℕ),
    d.SmallIndex a ∧ d.SmallIndex b ∧ d.SmallIndex r ∧
      ∀ᶠ j in atTop, ∃ i : Fin N, d.BoundsAt (π i) j (a j) (b j) (r j)

variable {d}

theorem SmallIndex.add {a b : ℕ → ℕ} (ha : d.SmallIndex a) (hb : d.SmallIndex b) :
    d.SmallIndex (fun j => a j + b j) := by
  intro ε hε
  filter_upwards [ha (ε / 2) (by positivity), hb (ε / 2) (by positivity),
    d.model.centres.scales.eventually (eventually_gt_atTop 0)] with j h₁ h₂ hj
  have hpos : (0 : ℝ) < (d.model.centres.scale j : ℝ) := by exact_mod_cast hj
  rw [pow_add]
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hpos, add_halves]

theorem BoundsAt.suitable {π : Projection G p} {j a b r : ℕ}
    (h : d.BoundsAt π j a b r) : d.Suitable π j (a + b + r) := by
  obtain ⟨E, hf, hi, hr⟩ := h.order
  exact ⟨h.toModelAt, floor_of_bounds π.A h.descent h.divides hf hi hr h.scalars⟩

theorem Bounds.choices (h : d.Bounds) : d.Choices := by
  obtain ⟨N, π, a, b, r, ha, hb, hr, h⟩ := h
  refine ⟨N, π, _, (ha.add hb).add hr, ?_⟩
  filter_upwards [h] with j hj
  obtain ⟨i, hi⟩ := hj
  exact ⟨i, hi.suitable⟩

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared
