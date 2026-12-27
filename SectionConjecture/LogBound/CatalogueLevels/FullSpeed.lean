import SectionConjecture.LogBound.CatalogueLevels.FullReadings

/-!
# The prescribed distance cap on the entire lift population

Trcal 45–55, trsync 179–186 and Proof-PrescribedRows §5.2. The ordinary
products on every lift are capped and the five reference rays have the
fixed speed of the format. Their triangle bound fits the original rank cap,
before choosing the accuracy, the regime or the schedule.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Frame

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Realization MeasuredFlags Centres

attribute [local instance] Frame.finite Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {S : MarkedWires.Shape} {width ε : ℝ} {t : ℕ}

/-- The normalized product and ray costs add to at most the prescribed
cap. The slack in the product of the two squares includes `(t - m)^2`,
where m is the maximal number of steps. -/
theorem distanceCap_of_speed :
    let F : Bands := ⟨S.format width, S.format width⟩
    max 0 ((ScaleCap.width * √(F.exponent : ℝ) + raySpeed S width ε t) / ScaleCap.width)
      ≤ distanceCap S width ε t := by
  intro F
  have hT : 0 < ScaleCap.width := by rw [rig_width]; norm_num
  let m : ℝ := ↑(F.common.levels ε + 4 : ℕ)
  let E : ℝ := F.exponent
  have hE : 0 ≤ E := Nat.cast_nonneg _
  have hs : (1 + (t : ℝ) * m) ^ 2 ≤ ((t : ℝ) ^ 2 + 1) * (m ^ 2 + 1) := by
    linarith only [sq_nonneg ((t : ℝ) - m)]
  refine max_le distanceCap_nonneg ((div_le_iff₀ hT).mpr ?_)
  calc
    _ = ((1 + (t : ℝ) * m) * √E) * ScaleCap.width := by
      change ScaleCap.width * √E + m * ((t : ℝ) * ScaleCap.width) * √E = _
      ring
    _ ≤ distanceCap S width ε t * ScaleCap.width := by
      refine mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) hT.le
      change ((1 + (t : ℝ) * m) * √E) ^ 2 ≤
        ((t : ℝ) ^ 2 + 1) * ((m ^ 2 + 1) * (E + 1)) + 1
      rw [mul_pow, Real.sq_sqrt hE, ← mul_assoc _ _ (E + 1)]
      exact (mul_le_mul hs (le_add_of_nonneg_right zero_le_one) hE (by positivity)).trans
        (le_add_of_nonneg_right zero_le_one)

namespace LayerDistances

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch} {N : ℕ} {vr : Grid.Rates}
  {G : GridInputs.Layer Q N vr} {h d : ℕ} {f : Frame S h d} {u : ℕ → ℕ} {σ : ℕ → ℝ}
  (L : f.LayerDistances Q G width ε σ t)

/-- Compare through the cold point even on discarded lifts. No Hodge
record, rank readings or bound on the discarded mass is needed. -/
theorem fullDistance_at_speed (he : 0 < ε) (hf : (f.wires sch.scale width ε).Fits u Q.Z.U)
    (hu : ∀ i, u i = sch.scale i ^ 2) (hp : L.AllProductCaps)
    (hr : L.RayBounds (raySpeed S width ε t)) :
    ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, |L.fullDistance i a j| ≤ distanceCap S width ε t := by
  have hw := sch.strictMono.tendsto_atTop.mono_left Q.free
  obtain ⟨_, _, om, oa, _⟩ := (f.wires sch.scale width ε).bounds he hf hu hw
  have hT : 0 < ScaleCap.width := by rw [rig_width]; norm_num
  filter_upwards [hp, hr, ProbeReadings.dist_cold_le_of_caps (fun i => (Q.engine i).arena) om,
    ProbeReadings.dist_cold_le_of_caps (fun i => (Q.engine i).arena) oa] with i p r hm ha a j
  have h₁ := hm _ (p a).1
  have h₂ := ha _ (p a).2
  rw [← Q.height i] at h₁ h₂
  rw [abs_of_nonneg (L.fullDistance_nonneg i a j)]
  unfold fullDistance
  refine le_trans (ProbeReadings.div_le_max hT (Real.sqrt_nonneg _) ?_) distanceCap_of_speed
  rw [add_mul]
  cases j with
  | F => exact (dist_triangle_right _ _ _).trans (add_le_add h₁ r.1)
  | E => exact (dist_triangle_right _ _ _).trans (add_le_add h₁ r.2.1)
  | graph => exact (dist_triangle_right _ _ _).trans (add_le_add h₁ r.2.2.1)
  | V ν => exact (dist_triangle_right _ _ _).trans (add_le_add h₁ (r.2.2.2.1 ν))
  | H => exact (dist_triangle_right _ _ _).trans (add_le_add h₂ r.2.2.2.2)

/-- The two source tests and the rank test for the very same rays.
The constant may be fixed to `distanceCap` in `PhysicalPrograms`. -/
theorem marked_bounds_at_speed {δ Bc : ℝ} (hδ : 0 < δ) (he : 0 < ε)
    (hf : (f.wires sch.scale width ε).Fits u Q.Z.U) (hu : ∀ i, u i = sch.scale i ^ 2)
    (hp : L.AllProductCaps) (hr : L.RayBounds (raySpeed S width ε t))
    (hB : distanceCap S width ε t ≤ Bc) :
    ∀ᶠ i in (Q.Z.U : Filter ℕ), (∀ a j, L.distance i a j ^ 2 ≤ Bc ^ 2) ∧
      ∀ ν : Request h d,
        (∀ j a, a ∈ f.good i →
          |L.fullProbe i ν j a - L.distance i a (Reference.probe ν j)| ≤
            PassiveWindows.allowance δ Bc / 2) ∧
        (∀ j a, |L.fullProbe i ν j a| ≤ Bc) := by
  have ha := half_pos (PassiveWindows.allowance_pos hδ (distanceCap_nonneg.trans hB))
  filter_upwards [L.fullDistance_at_speed he hf hu hp hr] with i hi
  have hb := fun a j => (hi a j).trans hB
  refine ⟨L.rank_sq_of_full hb, fun ν => ⟨fun j a h => ?_, fun j a => hb a _⟩⟩
  rw [L.fullProbe_eq ν j h, sub_self, abs_zero]
  exact ha.le

end LayerDistances
end SectionConjecture.LogBound.JointPlan.Frame
