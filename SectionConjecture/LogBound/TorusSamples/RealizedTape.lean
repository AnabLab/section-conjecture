import SectionConjecture.LogBound.Coding.ArcTransmission
import SectionConjecture.LogBound.TorusSamples.ArcRows
import SectionConjecture.LogBound.TorusSamples.ScalarFamilies

/-!
# Realization on all sufficiently late levels

Trperiod 856–935, trrank 45–83 and pocode 85–193. The two
correction series are now the designated arc evaluations and
their quotients. The only local condition on the equations is
the analytic vanishing needed for division.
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

open OAI.NumberTheory.Transcendence SmallColumns

open PeriodBounds MovingGates.Radial

/-- Uniform transmission of the actual scalar table. The common
point denominator is chosen before the cost and the level. -/
theorem realized_tape_over (r : Stages f C₁) (L : RationalRows.ListBound H P)
    (hι : RationalRows.RowsOver ι (P.graph ∘ RationalRows.core T H.forms))
    (he : α.exponent ≤ C₁)
    (W : FI) {h : ℕ} (d : ℕ) (hR : 1 < R)
    (sel v : Fin h → (Reserved.points (Slots σ ρ f.π.a) τ).α) (anchor : Fin h)
    (φ : F →+* qbar) (hθ : θ ≠ 0)
    (hp : ∀ o : Emb qbar, o.base ≠ none → o.abv (φ θ) < 1 → o.base = some ⟨p, Fact.out⟩)
    {a : ℕ} (ha : 0 < a) {B D₀ : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ x : (Slots σ ρ f.π.a ⊕ τ) → PowerSeries F,
      (∀ j, Clears ⟨p, Fact.out⟩ (RationalRows.weight Complexity.lie j)
        (PowerSeries.C (a : qbar) * PowerSeries.map φ (x j))) →
      (∀ j, Arch B D₀ (PowerSeries.map φ (x j))) →
      (∀ j, SmallColumns.Vanishes (V := Reserved.points (Slots σ ρ f.π.a) τ) ι φ θ R x
        (reservedRows (L.scaled ha) (r.level i) R j)) →
      SmallColumns.Realized ι q polys (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count)
        W d hR sel v anchor a r.window.toBand (R + L.size) C (r.round.k i)
        (reservedRows (L.scaled ha) (r.level i) R) x := by
  obtain ⟨A, hA, hrow⟩ := arc_rows_over ι φ r L hι he R (D₀ := D₀) ha hB
  let U := max A ((a : ℝ) ^ R + R * (1 + B))
  have hU : 0 ≤ U := hA.trans (le_max_left ..)
  obtain ⟨C, hC, ht⟩ := scalar_families_over ι q polys r (L.scaled ha) hι he W d hR sel v anchor
    (SmallColumns.scale a) φ hθ hp (R + L.size) hU (show 0 ≤ D₀ + 1 by positivity)
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  have hτ : 0 ≤ r.window.τ₁ / 2 := by
    have := r.window.gamma.1
    unfold Scales.Band.τ₁ Scales.Band.lower Scales.Band.upper
    positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrow, ht, hk.eventually (eventually_ge_atTop 1)] with i hr hi hki
  intro x hx hy hj
  refine SmallColumns.realize ι φ q polys (Real.one_le_rpow hki hτ) hi (Nat.le_add_right ..)
    L.weight hB hD (le_max_right ..) hx hy ?_ hj
  intro j
  obtain ⟨g, hg, hd, hu⟩ := hr x hx hy j
  refine ⟨g, hg, hd, fun v hv n => (hu v hv n).trans (Real.exp_le_exp.mpr ?_)⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) _

/-- Specialization when all constants in the given bound lie in the chosen field. -/
theorem realized_tape (r : Stages f C₁) (L : RationalRows.ListBound H P)
    (hι : (L.ground.field : Set k) ⊆ Set.range ι) (he : α.exponent ≤ C₁)
    (W : FI) {h : ℕ} (d : ℕ) (hR : 1 < R)
    (sel v : Fin h → (Reserved.points (Slots σ ρ f.π.a) τ).α) (anchor : Fin h)
    (φ : F →+* qbar) (hθ : θ ≠ 0)
    (hp : ∀ o : Emb qbar, o.base ≠ none → o.abv (φ θ) < 1 → o.base = some ⟨p, Fact.out⟩)
    {a : ℕ} (ha : 0 < a) {B D₀ : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ x : (Slots σ ρ f.π.a ⊕ τ) → PowerSeries F,
      (∀ j, Clears ⟨p, Fact.out⟩ (RationalRows.weight Complexity.lie j)
        (PowerSeries.C (a : qbar) * PowerSeries.map φ (x j))) →
      (∀ j, Arch B D₀ (PowerSeries.map φ (x j))) →
      (∀ j, SmallColumns.Vanishes (V := Reserved.points (Slots σ ρ f.π.a) τ) ι φ θ R x
        (reservedRows (L.scaled ha) (r.level i) R j)) →
      SmallColumns.Realized ι q polys (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count)
        W d hR sel v anchor a r.window.toBand (R + L.size) C (r.round.k i)
        (reservedRows (L.scaled ha) (r.level i) R) x :=
  realized_tape_over ι q polys r L (RationalRows.RowsOver.of_bound L hι) he W d hR sel v anchor
    φ hθ hp ha hB hD

end
end SectionConjecture.LogBound.TorusSamples
