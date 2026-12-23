import SectionConjecture.LogBound.Fibres.Window
import SectionConjecture.LogBound.Fibres.Receivers
import SectionConjecture.LogBound.Scales.Packets

/-!
# Height and simultaneous offsets on the same affine sample

Proposition 12.1 (`prop:two`), (12.3)–(12.4). The argument here uses
the stronger affine form of the pinned packet theorem. The remaining
geometric input is a collection of distinct labelled lifts over each
complete base value, with the given local records.
-/

open Filter SAV
open OAI.NumberTheory.Transcendence.Arith (affineHeight)
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages

open AV Marking Fibres

noncomputable section

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}

/-- The specialization, representatives and shift are chosen in that
order, all before the alternative marking w and the offset ν. -/
theorem Affine.marked (h : r.Affine) : ∀ᶠ i in atTop, ∀ hi : r.feasible i,
    let K : ℝ := b.model.centres.scale (r.round.index i)
    let k' : ℝ := r.round.k i
    let t := r.tower i hi
    let q := 2 * f.π.a
    let β := (q : ℝ) * (r.window.lambda₀ + r.window.lambda₀)
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2 < K ^ (1 - r.window.γ) * ρ ∧
      ∀ (E T : Type) [Field E] [NumberField E] [CommRing T] [IsDomain T]
        [Algebra E T] [Algebra.FiniteType E T] (coord : Fin b.model.centres.m → T),
        0 < sheetDegree E coord → ∀ a : T, a ≠ 0 → ∃ s : Sample E T,
          s.point a ≠ 0 ∧ 1 + affineHeight (s.point ∘ coord) ≤ K ^ (1 - r.window.γ) * ρ ∧
          (∀ H : ℝ, 1 + H ≤ K ^ (r.window.γ / 8) * (1 + affineHeight (s.point ∘ coord)) →
            1 + H + Real.log k' ≤ ρ * k' ^ r.window.α) ∧
          ∀ e : E →+* ℂ_[p], ∃ R : Representatives s (omega b.model.centres.base K) coord e,
            ∀ (H : Type) [Group H] [Finite H] [MulAction H (Records q t.n)]
              (d : ℕ) (B : R.Lifts H) (seed : R.reps → Records q t.n),
              Module.finrank ℚ E * sheetDegree E coord = d * Nat.card H →
              (∀ v : Records q t.n, ∃ g : H, ∀ y : Records q t.n, g • y = y + t.M • v) →
              ∃ z : Records q t.n, ∀ w ν ε, d ≤ k' ^ (ε : ℝ) →
                ρ / k' ^ (β + ε) ≤ (Nat.card (B.receiver seed z w ν) : ℝ) /
                  Nat.card (s.L →+* ℂ_[p]) := by
  filter_upwards [r.round.height b.model.centres.scales,
    r.round.increasing.tendsto_atTop.eventually_ge_atTop 1] with i hheight hk
  intro hi K k' t q β
  obtain ⟨ρ, hρ, hu, hl, hg⟩ := h.2 i
  refine ⟨ρ, hρ, hu, hl, ?_⟩
  intro E T _ _ _ _ _ _ coord hd a ha
  obtain ⟨s, hs, hn⟩ := hg E T coord hd a ha
  refine ⟨s, hn, hs.height, fun H hH => hheight ρ H hρ hl
    (hH.trans (mul_le_mul_of_nonneg_left hs.height (by positivity))), ?_⟩
  intro e
  obtain ⟨R, hR⟩ := representatives hs e
  refine ⟨R, ?_⟩
  intro H _ _ _ d B seed hdeg htr
  have hk' : 0 < k' := by unfold k'; exact_mod_cast (show 0 < r.round.k i by omega)
  exact B.cost seed hρ hk' hd hdeg hR htr (r.records i hi hk)

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
