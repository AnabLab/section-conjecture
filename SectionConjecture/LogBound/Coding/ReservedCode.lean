import SectionConjecture.LogBound.Coding.SharedCode
import SectionConjecture.LogBound.TorusSamples.Reserved

/-!
# Shared encoding at every reserved position

Proof-Bands §4 and pocode 148–193. Encode the actual row in
each equation slot at the division level of the sample. Put
the zero row in all other reserved positions.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSamples

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open RationalJets
open scoped Classical

open Coding GroundRows OutputJets Components
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters

variable [Algebra.IsAlgebraic ℚ k] {τ : Type} {P : Data k (Slots σ ρ f.π.a) τ}
  [Finite σ] [Finite ρ] [Finite τ]
  {F : Type} [Field F] [NumberField F] (ι : F →+* k) {θ : F} {R r₀ : ℕ}
  (q : Pair (Reserved.points (Slots σ ρ f.π.a) τ) ⟨p, Fact.out⟩ θ R)
  (polys : Polynomials (Reserved.points (Slots σ ρ f.π.a) τ) q.β R)

/-- The output codes are chosen before instantiating the embedding,
the centres and the evaluation order. -/
theorem transmit_reserved_over (r : Stages f C₁) (L : RationalRows.ListBound H P)
    (hι : RationalRows.RowsOver ι (P.graph ∘ RationalRows.core T H.forms))
    (he : α.exponent ≤ C₁)
    (hr : 0 < r₀) (hR : r₀ ≤ R) (W : FI) (h d : ℕ) :
    ∀ᶠ i in atTop, ∃ u :
      (Reserved.systems (Slots σ ρ f.π.a) τ T.chart.count W h d R).shape.equations.α →
        IntegerEncodingPolynomial (arity (Reserved.points (Slots σ ρ f.π.a) τ)), ∀ j :
        (Reserved.systems (Slots σ ρ f.π.a) τ T.chart.count W h d R).shape.equations.α,
      Encodes ι q polys r.window.toBand (r.round.k i) r₀ (reservedRows L (r.level i) R j)
        (u j) := by
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  have ha : 0 ≤ r.window.τ₁ := by
    have := r.window.gamma.1
    unfold Scales.Band.τ₁ Scales.Band.lower Scales.Band.upper
    positivity
  filter_upwards [hk.eventually (transmit_rows_over ι q polys L r.window.toBand hι hr hR),
    hk.eventually (eventually_ge_atTop 1)] with i hi hki
  have hsmall := MarkedJets.absorb r he i (by exact_mod_cast hki)
  have hl := hsmall.trans (Real.rpow_le_rpow_of_exponent_le hki
    (show r.window.τ₁ / 4 ≤ r.window.τ₁ / 2 by linarith))
  choose u hu using fun j => hi (r.level i) hl (reservedRows L (r.level i) R j) (by
    by_cases hj : j ∈ Set.range (position H τ W h d R)
    · obtain ⟨a, rfl⟩ := hj
      exact .inr ⟨a, reserved_at L W h d (r.level i) R a⟩
    · exact .inl (reserved_zero L W h d (r.level i) R hj))
  exact ⟨u, hu⟩

/-- Specialization when all constants in the given bound lie in the chosen field. -/
theorem transmit_reserved (r : Stages f C₁) (L : RationalRows.ListBound H P)
    (hι : (L.ground.field : Set k) ⊆ Set.range ι) (he : α.exponent ≤ C₁)
    (hr : 0 < r₀) (hR : r₀ ≤ R) (W : FI) (h d : ℕ) :
    ∀ᶠ i in atTop, ∃ u :
      (Reserved.systems (Slots σ ρ f.π.a) τ T.chart.count W h d R).shape.equations.α →
        IntegerEncodingPolynomial (arity (Reserved.points (Slots σ ρ f.π.a) τ)), ∀ j :
        (Reserved.systems (Slots σ ρ f.π.a) τ T.chart.count W h d R).shape.equations.α,
      Encodes ι q polys r.window.toBand (r.round.k i) r₀ (reservedRows L (r.level i) R j)
        (u j) :=
  transmit_reserved_over ι q polys r L (RationalRows.RowsOver.of_bound L hι) he hr hR W h d

end
end SectionConjecture.LogBound.TorusSamples
