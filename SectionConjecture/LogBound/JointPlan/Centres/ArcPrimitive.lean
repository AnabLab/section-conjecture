import SectionConjecture.Foundations.MvPowerSeriesJacobian
import SectionConjecture.LogBound.PeriodFlags.RelativeRowTaylor

/-!
# Evaluating a primitive on the sampled arc

A closed system of regular partials only has to match the Lie
displacement after contraction with the velocity of the endpoint.
The missing constant is fixed by the sampled Lie coordinate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open MvPowerSeries PeriodFlags

variable {h d R : ℕ} {V : Type} {S : MarkedWires.Shape} {H : Ranks.Hodge h d R}

/-- Evaluation of the differential along the actual one-dimensional arc. -/
def ArcVelocity (slots : (Fin h ⊕ Fin h) ↪ V) (δ : V → PowerSeries ℂ)
    (ω : Fin h → Fin h → MvPowerSeries (Fin h) ℂ) : Prop :=
  ∀ l, (∑ j, subst (fun k => δ (slots (.inl k))) (ω j l) *
    pderiv () (δ (slots (.inl j)))) = pderiv () (δ (slots (.inr l)))

/-- The full displacement identity tests exactly one derivative in the
time variable. It need not detect the individual transverse partials. -/
theorem arc_graph_iff (slots : (Fin h ⊕ Fin h) ↪ V) (δ : V → PowerSeries ℂ)
    (hδ : ∀ k, PowerSeries.constantCoeff (δ k) = 0)
    (Z : Fin h → MvPowerSeries (Fin h) ℂ)
    (ω : Fin h → Fin h → MvPowerSeries (Fin h) ℂ)
    (hZ : ∀ j l, jetPartial j (Z l) = ω j l) :
    (∀ l, subst (fun k => δ (slots (.inl k))) (Z l - C (constantCoeff (Z l))) =
      δ (slots (.inr l))) ↔ ArcVelocity slots δ ω := by
  let u := fun k => δ (slots (.inl k))
  have hu : ∀ k, constantCoeff (u k) = 0 := fun k => hδ _
  have hs : HasSubst u := hasSubst_of_constantCoeff_zero hu
  have eq (l) : pderiv () (subst u (Z l - C (constantCoeff (Z l)))) =
      ∑ j, subst u (ω j l) * pderiv () (u j) := by
    rw [pderiv_subst_eq_sum hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sub, pderiv_C, sub_zero, show pderiv j (Z l) = ω j l from hZ j l]
  constructor
  · intro graph l
    exact (eq l).symm.trans (congrArg (pderiv ()) (graph l))
  · intro speed l
    refine pderiv.ext (fun i => ?_) ?_
    · cases i
      exact (eq l).trans (speed l)
    · rw [show constantCoeff (δ (slots (.inr l))) = 0 from hδ _]
      exact constantCoeff_subst_eq_zero hs hu (by simp)

/-- The same truncation map that occurs in the relative rows restores
the constant term for every order, including order zero. -/
theorem logJet_restore (i : Fin R) (Z : MvPowerSeries (Fin h) ℂ) {c : ℂ}
    (hc : constantCoeff Z = c) :
    logJet i Z = logJet i (Z - C (constantCoeff Z)) + algebraMap ℂ _ c := by
  let J := logJetHom (h := h) i
  change J Z = J (Z - C (constantCoeff Z)) + _
  rw [map_sub, c_eq_algebraMap, J.commutes, hc, sub_add_cancel]

/-- Choose the actual primitive in both locations. The arc condition
uses only the pulled-back differential, and the common branch is free. -/
theorem exists_primitive_locations (A : HodgeData S H)
    {a : ℕ} (ha : 0 < a) {θ t : ℂ} (hθ : θ ≠ 0) (ht : t ≠ 0)
    (c : A.jets.pointVariables.α → ℂ)
    (Z : Bool → Fin h → MvPowerSeries (Fin h) ℂ)
    (inv : Bool → Matrix (Fin h) (Fin h) ℂ)
    (ω : Fin h → Fin h → MvPowerSeries (Fin h) ℂ)
    (hZ : ∀ j l, jetPartial j (Z true l) = ω j l)
    (hc : ∀ l, constantCoeff (Z true l) = c (A.jets.torusAndLie (.inr l)) - 1)
    (speed : ArcVelocity A.jets.torusAndLie A.jets.displacement ω) :
    ∃ (p : Location A false) (q : Location A true),
      p.inputScale = q.inputScale ∧ p.inputScale = A.scales a ∧
      p.theta = θ ∧ q.theta = t ∧ p.point = A.jets.common ∧ q.point = c ∧
      p.inversePeriods = inv false ∧ q.inversePeriods = inv true ∧
      (∀ i l, logJet i (Z false l) = p.log i l) ∧
      ∀ i l, logJet i (Z true l) = q.log i l := by
  let g : Bool → Fin h → MvPowerSeries (Fin h) ℂ := fun b l =>
    if b then Z true l - C (constantCoeff (Z true l)) else Z false l
  have graph := (arc_graph_iff A.jets.torusAndLie A.jets.displacement A.jets.displacement_zero (Z true) ω hZ).mpr speed
  obtain ⟨p, q, e, hp, e₁, e₂, e₃, e₄, e₅, e₆, h, k⟩ :=
    exists_sampled_locations A ha hθ ht c g inv graph
  refine ⟨p, q, e, hp, e₁, e₂, e₃, e₄, e₅, e₆, fun i l => (h i l).symm, fun i l => ?_⟩
  exact (logJet_restore i (Z true l) (hc l)).trans (k i l).symm

end SectionConjecture.LogBound.JointPlan.Centres
