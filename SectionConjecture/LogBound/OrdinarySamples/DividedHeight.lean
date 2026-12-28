import SectionConjecture.LogBound.CostedLists.Heights
import SectionConjecture.LogBound.MarkedCentres.ChangeConstants
import SectionConjecture.LogBound.MarkedJets.Uniform

/-!
# The height of the actual divided coordinates

Trchoice 34–60. The affine height in the inverse chart and the route
is the height of the selected left coordinates. Use the marked
alternative of the same packet for all these projections.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OrdinarySamples

noncomputable section

open SAV IntermediateField Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling CostedLists

variable [Finite σ] [Finite ρ] [NumberField f.π.F] [Algebra f.π.F ℂ]

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in
/-- One majorant for every level under the chosen exponent, every
label and every projection of the left coordinates. -/
theorem divided_height (r : Stages f C₁) (he : e ≤ C₁) (H : D.ListOnOpen z α K e) :
    ∃ L : ℝ, 1 ≤ L ∧
      ∀ {E : IntermediateField f.π.F ℂ_[p]} {B : Disk l.T ℂ_[p]}
        {W : Set (D.S → ℂ_[p])} {t i : ℕ}
        {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
        (w : Box f.π.A (2 * f.π.a) U₀) (P : Packet r E D B W t i w.q)
        {a : P.Label} (C : Centre P a H) {X : Type} (j : X → σ),
      1 + affineHeight (C.g.q (r.level i) ∘ u ∘ j) ≤ L * commonHeight w P := by
  obtain ⟨L, hL, price⟩ := MarkedJets.uniform r he H 0
  refine ⟨L, hL, ?_⟩
  intro E B W t i U₀ w P a C X j
  have hk : 1 ≤ (r.round.k i : ℝ) := P.size.le
  have hn : 1 ≤ r.round.k i := by exact_mod_cast hk
  have hh := (le_add_of_nonneg_right (affineHeight_nonneg _)).trans (price C.g 0 hn)
  have hproj := affineHeight_comp_le (Set.finite_range (MarkedJets.entries C.g (r.level i)))
    (fun x => Sum.inl (j x))
  refine (add_le_add le_rfl hproj).trans (hh.trans ?_)
  have ht : 0 ≤ r.window.τ₁ := by
    have hg := r.window.gamma.1
    unfold Band.τ₁ Band.lower Band.upper
    positivity
  have hx := affineHeight_nonneg (r.closedTuple E i P.point.Z.B P.point.C.sample.s)
  have hbase : 0 ≤ (r.round.k i : ℝ) := zero_le_one.trans hk
  unfold commonHeight markedHeight
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (Real.rpow_nonneg hbase _)) (zero_le_one.trans hL))
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk
    (by linarith)) (zero_le_one.trans hL)) (le_add_of_nonneg_right (Real.log_nonneg hk))
    (add_nonneg zero_le_one hx) (by positivity)

end
end SectionConjecture.LogBound.OrdinarySamples
