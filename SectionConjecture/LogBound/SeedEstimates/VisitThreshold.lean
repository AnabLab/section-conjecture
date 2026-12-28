import SectionConjecture.LogBound.SeedEstimates.CapFoot
import SectionConjecture.LogBound.SeedEstimates.InteriorStops

/-!
# One height threshold for the reference radii

Trmark 155–220 and trcal 114–189. The finite chart family and
positive lower bounds on both speeds precede the height. The wire,
sample exponent, cusp multiplier and angles may vary thereafter.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems
open DiagramBounds FourierGates Filter RootedSweep

/-- The two landing radii, the visit cutoff and the neighbourhood
radius can be met simultaneously for every issued wire. -/
theorem visit_threshold {J : Type} [Finite J] {u t : ℝ} (hu : 0 < u) (ht : 0 < t)
    (r δ r₀ η : J → ℝ) (hr : ∀ j, 0 < r j) (hδ : ∀ j, 0 < δ j)
    (hr₀ : ∀ j, 0 < r₀ j) (hη : ∀ j, 0 < η j) :
    ∀ᶠ k : ℝ in atTop, 1 ≤ k ∧ Real.exp (-k / 4) ≤ 1/8 ∧
      ∀ j, Real.exp (-k / 4) ≤ r j ∧ Real.exp (-k / 4) ≤ δ j ∧
        Real.exp (-(k ^ t)) ≤ δ j ∧ 4 * Real.exp (-(u * k)) ≤ r₀ j ∧
        ∀ {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
          {w : Wire L ℓ σ} {D H M : ℝ} {m n₀ C₀ : ℕ},
          w.Issued k D H u t M m n₀ C₀ →
          Real.exp (-ℓ.S true) < η j ∧
          ∀ (x θ : Circle) {s τ : ℂ}, Source.AtAngles ℓ x θ s τ →
            ‖s‖ ≤ δ j ∧ ‖Puiseux.q τ‖ ≤ δ j := by
  have quarter : Tendsto (fun k : ℝ => Real.exp (-k / 4)) atTop (nhds 0) := by
    simpa only [Function.comp_def, id_eq, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  have sample : Tendsto (fun k : ℝ => Real.exp (-(k ^ t))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop ht)
  have each (j : J) : ∀ᶠ k : ℝ in atTop, Real.exp (-k / 4) ≤ r j ∧
      Real.exp (-k / 4) ≤ δ j ∧ Real.exp (-(k ^ t)) ≤ δ j ∧ Real.exp (-(k ^ t)) < η j ∧
      (0 ≤ k ∧ 4 * Real.exp (-(u * k)) ≤ r₀ j) ∧ (0 ≤ k ∧ 4 * Real.exp (-(u * k)) ≤ δ j) :=
    (quarter.eventually (ge_mem_nhds (hr j))).and <|
      (quarter.eventually (ge_mem_nhds (hδ j))).and <|
      (sample.eventually (ge_mem_nhds (hδ j))).and <|
      (sample.eventually (gt_mem_nhds (hη j))).and <|
      (cusp_threshold hu (hr₀ j)).and (cusp_threshold hu (hδ j))
  filter_upwards [eventually_ge_atTop 1,
    quarter.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    eventually_all.2 each] with k hk eighth hj
  refine ⟨hk, eighth, fun j => ?_⟩
  obtain ⟨hrj, hδj, hsj, hηj, cut₀, cut⟩ := hj j
  refine ⟨hrj, hδj, hsj, cut₀.2, fun {L ℓ σ w D H M m n₀ C₀} issued => ?_⟩
  have hS : Real.exp (-ℓ.S true) ≤ Real.exp (-(k ^ t)) := by
    rw [issued.sample]
    exact Real.exp_le_exp.2 (neg_le_neg (Real.rpow_le_rpow_of_exponent_le hk issued.sampling))
  refine ⟨hS.trans_lt hηj, fun x θ s τ h => ?_⟩
  rw [h.radii.1, h.radii.2]
  exact ⟨hS.trans hsj, (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)).trans
    (issued.cusp_clearance le_rfl cut).1⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
