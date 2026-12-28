import SectionConjecture.LogBound.CostedLists.Heights

/-!
# The height allowance on one physical packet

Trperiod (11.1), trchoice §23.5. The height is evaluated on the
same closed point as the one used to price the ordinary transport.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.CostedLists

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)

omit [NumberField f.π.F] in
/-- Any fixed multiple of the common height is eventually below the
physical scale, uniformly over the marked packet. -/
theorem commonHeight_eventually_le (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ i in atTop, ∀ P : Packet r E D B W t i w.q,
      C * commonHeight w P ≤ (r.round.k i : ℝ) := by
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  have key : ∀ u : ℝ, u < 1 →
      ∀ᶠ i in atTop, C * (r.round.k i : ℝ) ^ u ≤ (r.round.k i : ℝ) / 2 := by
    intro u hu
    have he := (tendsto_rpow_atTop (sub_pos.2 hu)).comp hk
    filter_upwards [hk.eventually_gt_atTop 0, he.eventually_ge_atTop (2 * C)] with i h0 h2
    have h2' : 2 * C ≤ (r.round.k i : ℝ) ^ (1 - u) := h2
    calc C * (r.round.k i : ℝ) ^ u
        ≤ ((r.round.k i : ℝ) ^ (1 - u) / 2) * (r.round.k i : ℝ) ^ u :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h0.le _)
      _ = (r.round.k i : ℝ) / 2 := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add h0, sub_add_cancel, Real.rpow_one]
  obtain ⟨hg0, hg1⟩ := r.window.gamma
  have h₁ : 2 * r.window.τ₁ + r.window.α < 1 := by
    simp only [Scales.Band.τ₁, Scales.Band.lower, Scales.Band.upper, Scales.Band.α]
    linarith
  have h₂ : 6 * r.window.upper < 1 := by
    simp only [Scales.Band.upper]
    linarith
  filter_upwards [key _ h₁, key _ h₂] with i ha hb
  intro P
  have hK : 0 < (r.round.k i : ℝ) := lt_trans one_pos P.size
  have hα : 0 ≤ (r.round.k i : ℝ) ^ r.window.α := Real.rpow_nonneg hK.le _
  have hH : markedHeight w P ≤ (r.round.k i : ℝ) ^ r.window.α :=
    (P.point.C.height : markedHeight w P ≤ _).trans
      (mul_le_of_le_one_left hα P.point.available.2.1)
  have hc : commonHeight w P ≤ (r.round.k i : ℝ) ^ (2 * r.window.τ₁ + r.window.α) +
      (r.round.k i : ℝ) ^ (6 * r.window.upper) := by
    unfold commonHeight
    rw [Real.rpow_add hK]
    gcongr
  calc C * commonHeight w P
      ≤ C * ((r.round.k i : ℝ) ^ (2 * r.window.τ₁ + r.window.α) +
          (r.round.k i : ℝ) ^ (6 * r.window.upper)) :=
        mul_le_mul_of_nonneg_left hc hC
    _ ≤ (r.round.k i : ℝ) / 2 + (r.round.k i : ℝ) / 2 := by rw [mul_add]; exact add_le_add ha hb
    _ = (r.round.k i : ℝ) := by ring

end
end SectionConjecture.LogBound.CostedLists
