import SectionConjecture.LogBound.Markings.Events
import SectionConjecture.LogBound.Markings.Towers

/-!
# One closed point for all alternate markings and requests

The geometric input left in Proposition 12.1 is the construction of the
component with separated split lifts, its degree and translation action.
Given such a component we use the split-sheet theorem exactly once.
The loss for passing from relative to absolute embeddings is included.
-/

open Filter SAV
open OAI.NumberTheory.Transcendence.Arith (affineHeight)

namespace SectionConjecture.LogBound

noncomputable section

variable {p : ℕ} [Fact p.Prime]

namespace Marking

open Inputs.SplitSheets

/-- Data of a marked component in Proposition 12.1 (`prop:two`), after
passing to the field of constants E. For H take the opposite of the
stabilizer of the component. Its action is on the records in the full
level. The degree factor d is [E₀ : ℚ] times the degree of the
unmarked model. No irreducibility of specialized fibers is required. -/
structure Component {m : ℕ} (a : Fin m → ℂ_[p]) (r : ℝ) (h : ℕ) (c : Tower) where
  E : Type
  [field : Field E]
  [number : NumberField E]
  cover : Cover E m
  avoid : cover.B
  nz : avoid ≠ 0
  H : Type
  [group : Group H]
  [finite : Finite H]
  [act : MulAction H (Records h c.n)]
  lifts : SplitLifts cover a r H
  translations : ∀ z : Records h c.n, c.M • z ∈ MulAction.orbit H (0 : Records h c.n)
  d : ℕ
  degree : Module.finrank ℚ E * cover.degree = d * Nat.card H

attribute [instance] Component.field Component.number Component.group Component.finite Component.act

namespace Component

variable {m h : ℕ} {a : Fin m → ℂ_[p]} {r : ℝ} {c : Tower}
  (V : Component a r h c) (t : V.cover.Point)

/-- No other choice of point is made when ν varies. -/
def receiver (w : Records h c.D) (ν : Fin h → ℤ) : Set (t.D →+* ℂ_[p]) :=
  V.lifts.event t (c.request w ν)

/-- The local relation of each sheet suffices for (12.4)
(`eq:gridpoints`) on the whole receiving event. -/
theorem offset {w : Records h c.D} {ν : Fin h → ℤ} {σ : t.D →+* ℂ_[p]}
    (hσ : σ ∈ V.receiver t w ν) {A : Type} [AddCommGroup A]
    (b : Basis h c.n A) (R R₀ : A)
    (local_record : ∀ g, σ ∈ t.hits (V.lifts.sheet g) → R = R₀ + b.map (g • 0)) :
    c.alternative b R w = R₀ + (c.shortBasis b).map (reduce c.N ν) ∧
      c.Q b R w = c.N • R₀ := by
  obtain ⟨g, hg, hh⟩ := hσ
  exact c.offset b R R₀ w ν (hg ▸ local_record g hh)

/-- Numerical conditioning bound. B bounds the record count exponent,
and ε absorbs the (subpower) degree factor d/c₀. -/
theorem cost {c₀ ρ k B : ℝ} (hc : 0 < c₀) (hρ : 0 < ρ) (hk : 0 < k)
    (hB : (Nat.card (Records h c.n) : ℝ) ≤ k ^ B)
    (hits : ∀ g, c₀ * ρ / V.cover.degree ≤
      (Nat.card (t.hits (V.lifts.sheet g)) : ℝ) / Module.finrank V.E t.D)
    (w : Records h c.D) (ν : Fin h → ℤ) (ε : ℝ) (he : V.d ≤ c₀ * k ^ ε) :
    ρ / k ^ (B + ε) ≤ (Nat.card (V.receiver t w ν) : ℝ) / Nat.card (t.D →+* ℂ_[p]) := by
  let _ : NeZero c.n := ⟨c.full.ne'⟩
  have hcard : 0 < Nat.card (Records h c.n) := Nat.card_pos
  have hd : 0 < V.d := Nat.pos_of_mul_pos_right
    (V.degree ▸ Nat.mul_pos Module.finrank_pos V.cover.positive)
  refine le_trans ?_ (V.lifts.mass t (c.attainable V.translations w ν) V.degree
    (mul_pos hc hρ).le hits)
  rw [div_le_div_iff₀ (by positivity) (by positivity), Real.rpow_add hk]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul he hB (by positivity) (by positivity)) hρ.le) ?_
  exact le_of_eq (by ring)

end Component
end Marking

namespace Counterexample.Coordinates.Prepared.Stages

open AV Marking

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u} {f : b.Fixed} {C₁ : ℕ} (r : Stages f C₁)

/-- Proposition 12.1, selection and (12.3) (`eq:dens5`) for *all*
marked components at the chosen scale. The quantified order makes
the packet proportion independent of the component, and the point
independent of all requests, alternate markings and power losses.
Part (1) is `Tower.enumeration` for each transported basis, and the
offset formula of part (2) is `Component.offset`. -/
theorem marked : ∀ᶠ i in atTop, ∀ hi : r.feasible i,
    let K : ℝ := b.model.centres.scale (r.round.index i)
    let k' : ℝ := r.round.k i
    let h := 2 * f.π.a
    let B := (h : ℝ) * (r.window.lambda₀ + r.window.lambda₀)
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2 < K ^ (1 - r.window.γ) * ρ ∧
      ∀ V : Component b.model.centres.base (Real.exp (-K)) h (r.tower i hi),
        ∃ t : V.cover.Point, t.eval V.avoid ≠ 0 ∧
          1 + affineHeight t.base ≤ K ^ (1 - r.window.γ) * ρ ∧
          (∀ H : ℝ, 1 + H ≤ K ^ (r.window.γ / 8) * (1 + affineHeight t.base) →
            1 + H + Real.log k' ≤ ρ * k' ^ r.window.α) ∧
          ∀ w ν ε, V.d ≤ r.c₀ * k' ^ ε →
            ρ / k' ^ (B + ε) ≤ (Nat.card (V.receiver t w ν) : ℝ) / Nat.card (t.D →+* ℂ_[p]) := by
  filter_upwards [r.packets, r.round.increasing.tendsto_atTop.eventually_ge_atTop 1]
    with i hp hk
  intro hi
  obtain ⟨ρ, hρ, hu, hl, hg⟩ := hp
  refine ⟨ρ, hρ, hu, hl, ?_⟩
  intro V
  obtain ⟨t, ht, hh, hH, hs⟩ := hg V.E V.cover V.avoid V.nz
  have hk' : (0 : ℝ) < r.round.k i := by exact_mod_cast (show 0 < r.round.k i by omega)
  exact ⟨t, ht, hh, hH, V.cost t r.pos hρ hk' (r.records i hi hk)
    (fun g => hs _ (V.lifts.sheet g))⟩

end Counterexample.Coordinates.Prepared.Stages
end
end SectionConjecture.LogBound
