import SectionConjecture.LogBound.RationalRows.EquationRows
import SectionConjecture.LogBound.Coding.ReservedCode

/-!
# Price all the reserved equations on the arc

Trperiod 886–935. At each sample level absorb the coefficient
cost and the degree cost into the same sublinear offset. The
slope and the p-free denominator exponent stay fixed.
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

open OAI.NumberTheory.Transcendence PeriodBounds MovingGates.Radial
open MvPolynomial

variable [Algebra.IsAlgebraic ℚ k] {τ : Type} {P : Data k (Slots σ ρ f.π.a) τ}
  [Finite σ] [Finite ρ] [Finite τ]
  {F : Type} [Field F] [NumberField F] (ι : F →+* k) (φ : F →+* qbar)

/-- A uniform price for evaluation in every slot, including the padding. -/
theorem arc_rows_over (r : Stages f C₁) (L : RationalRows.ListBound H P)
    (hι : RationalRows.RowsOver ι (P.graph ∘ RationalRows.core T H.forms))
    (he : α.exponent ≤ C₁)
    (R : ℕ) {a : ℕ} (ha : 0 < a) {B D₀ : ℝ} (hB : 0 ≤ B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop, ∀ x : (Slots σ ρ f.π.a ⊕ τ) → PowerSeries F,
      (∀ j, Clears ⟨p, Fact.out⟩ (RationalRows.weight lie j)
        (PowerSeries.C (a : qbar) * PowerSeries.map φ (x j))) →
      (∀ j, Arch B D₀ (PowerSeries.map φ (x j))) →
      ∀ j, ∃ g : MvPolynomial (Slots σ ρ f.π.a ⊕ τ) F,
        map ι g = reservedRows (L.scaled ha) (r.level i) R j ∧
        Clears ⟨p, Fact.out⟩ (R + L.size) (PowerSeries.map φ (eval₂ PowerSeries.C x g)) ∧
        Arch (A * (r.round.k i : ℝ) ^ (r.window.τ₁ / 2)) (D₀ + 1)
          (PowerSeries.map φ (eval₂ PowerSeries.C x g)) := by
  let _ := Fintype.ofFinite (Slots σ ρ f.π.a ⊕ τ)
  obtain ⟨C, hC, hc⟩ := L.evaluate_rows_over ι φ (p := ⟨p, Fact.out⟩) (L := D₀) ha hι hB
  refine ⟨(R + (L.size : ℝ)) * C, by positivity, ?_⟩
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with i hi
  have hτ : 0 ≤ r.window.τ₁ := by
    have := r.window.gamma.1
    unfold Scales.Band.τ₁ Scales.Band.lower Scales.Band.upper
    positivity
  have hl := (MarkedJets.absorb r he i (by exact_mod_cast hi)).trans
    (Real.rpow_le_rpow_of_exponent_le hi (show r.window.τ₁ / 4 ≤ r.window.τ₁ / 2 by linarith))
  intro x hx h j
  let W := Reserved.points (Slots σ ρ f.π.a) τ
  by_cases hj : j ∈ Set.range (position H τ W 0 0 R)
  · obtain ⟨b, rfl⟩ := hj
    rw [reserved_at (L.scaled ha) W 0 0]
    obtain ⟨g, hg, hd, hu⟩ := hc (r.level i) R b x hx h
    refine ⟨g, hg, hd, fun v hv n => (hu v hv n).trans (Real.exp_le_exp.mpr ?_)⟩
    refine add_le_add_left ?_ _
    unfold RationalRows.Bound.order
    push_cast
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  · rw [reserved_zero (L.scaled ha) W 0 0 _ _ hj]
    refine ⟨0, map_zero _, ?_, ?_⟩
    · simp only [eval₂_zero, map_zero]
      exact Clears.mono (Clears.of_integral fun n => by
        rw [map_zero]
        exact isIntegral_zero)
        (Nat.zero_le _)
    · intro v hv n
      simpa using (Real.exp_pos _).le

/-- Specialization when all constants in the given bound lie in the chosen field. -/
theorem arc_rows (r : Stages f C₁) (L : RationalRows.ListBound H P)
    (hι : (L.ground.field : Set k) ⊆ Set.range ι) (he : α.exponent ≤ C₁)
    (R : ℕ) {a : ℕ} (ha : 0 < a) {B D₀ : ℝ} (hB : 0 ≤ B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop, ∀ x : (Slots σ ρ f.π.a ⊕ τ) → PowerSeries F,
      (∀ j, Clears ⟨p, Fact.out⟩ (RationalRows.weight lie j)
        (PowerSeries.C (a : qbar) * PowerSeries.map φ (x j))) →
      (∀ j, Arch B D₀ (PowerSeries.map φ (x j))) →
      ∀ j, ∃ g : MvPolynomial (Slots σ ρ f.π.a ⊕ τ) F,
        map ι g = reservedRows (L.scaled ha) (r.level i) R j ∧
        Clears ⟨p, Fact.out⟩ (R + L.size) (PowerSeries.map φ (eval₂ PowerSeries.C x g)) ∧
        Arch (A * (r.round.k i : ℝ) ^ (r.window.τ₁ / 2)) (D₀ + 1)
          (PowerSeries.map φ (eval₂ PowerSeries.C x g)) :=
  arc_rows_over ι φ r L (RationalRows.RowsOver.of_bound L hι) he R ha hB

end
end SectionConjecture.LogBound.TorusSamples
