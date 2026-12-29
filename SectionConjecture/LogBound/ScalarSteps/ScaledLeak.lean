import SectionConjecture.LogBound.ScalarSteps.Complex
import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Displacement

/-!
# Scalar return loops in source signal units

The unit of length is the physical signal R. Rescale the distance
errors and the radii, keeping the measure of the exceptional part
of the circle unchanged. In particular the two tolerances in the
leakage budget must be distinguished here.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open Filter OAI.NumberTheory.Transcendence
open scoped Matrix.Norms.L2Operator
open Schanuel Presentation Circuit ShiftedLattice CAT Leakage
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames FlagConstruction TorusPaths

variable {ι : Type} {w : ThermalScale ι} {V : ThermalReg w} {D : ι → ℕ}
  [∀ j, NeZero (D j)] {E : ThermalSystem w} [E.Kit] {R ρ H t T B ζ τ : ℝ}

/-- One direction, before taking limits. The radius and centre
tolerance use R, whereas the boundary exception is at most τ. -/
private theorem rows (pos : 0 < R) (q : ErrorBudget ρ t T (B * 2) ζ τ τ)
    (tune : Tuned w D (R * ρ) H) {x y : StateLimit E V}
    (short : tailNorm (StateLimit.cold E V) x (R * t) ≤ R * ρ / 2)
    (deep : tailNorm (StateLimit.cold E V) x (R * T) ≤ R * ζ / 2)
    {m : Bool → Finset (Mask V)} {M : ∀ j, ModeMat (V j) (D j)}
    (data : AnalyticData V D (fun _ => ⊤) (R * ρ) H m M)
    (test : ∀ b, ∀ l ∈ m b, l.LiftSuccess x (if b then y else x)
      (R * B) (R * τ / 2) τ) :
    ∀ᶠ n in hyperfilter ℕ, E.pal.leak
      (E.cold (mode w D) ⊠ x.rep n) (E.cold (mode w D) ⊠ y.rep n) M ≤
        10^6 * (R * ρ) := by
  let := CauchyBound.holds
  let := ShearLaws.holds
  have h := q.scale pos
  rw [← mul_assoc R B 2] at h
  have hl := E.pal.eventually_estimate E.tailed h
    (menu := m) ((tailNorm_comm ..).trans_le short) ((tailNorm_comm ..).trans_le deep)
    (by rw [mul_div_cancel_right₀ _ two_ne_zero]; exact test)
    (StateLimit.lim_pure E (E.cold V)) x.lim_rep y.lim_rep
  exact hl.mono fun _ hn => hn data tune (.cold _ _)

/-- Two directions at the same physical signal. The price is linear
in R, with a constant independent of the replica exponent. -/
theorem scaled_displacement (pos : 0 < R) (q : ErrorBudget ρ t T (B * 2) ζ τ τ)
    (tune : Tuned w D (R * ρ) H) {X : Bool → StateLimit E V}
    (short : ∀ a, tailNorm (StateLimit.cold E V) (X a) (R * t) ≤ R * ρ / 2)
    (deep : ∀ a, tailNorm (StateLimit.cold E V) (X a) (R * T) ≤ R * ζ / 2)
    {m : ReturnMasks V} {d : JetRegister V D ⇝ JetRegister V D}
    (data : BidirectionalCauchyData V D (R * ρ) H m d.mat d.back)
    (lifts : ∀ a b, ∀ l ∈ m a b, l.LiftSuccess (X a) (X b) (R * B) (R * τ / 2) τ) :
    dist (run d (StateLimit.cold E (mode w D) ⊠ X false))
      (StateLimit.cold E (mode w D) ⊠ X true) ≤ 3 * 10^6 * (R * ρ) := by
  let := CauchyBound.holds
  let := ShearLaws.holds
  have fw := rows pos q tune (y := X true) (short false) (deep false) data.forward.some
    (by intro b; cases b; exact lifts false false; exact lifts false true)
  have bw := rows pos q tune (y := X false) (short true) (deep true) data.backward.some
    (by intro b; cases b; exact lifts true true; exact lifts true false)
  have a := (StateLimit.lim_pure E (E.cold (mode w D))).pack (X false).lim_rep
  have b := (StateLimit.lim_pure E (E.cold (mode w D))).pack (X true).lim_rep
  apply le_of_tendsto ((a.run d).dist b)
  filter_upwards [fw, bw] with n hf hb
  refine (PathCalibration.dist_run_le_leak_cross E.pal _ _ d
    (CauchyBound.bound data.forward.some tune).moderate
    (CauchyBound.bound data.backward.some tune).moderate).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 2))
    hb).trans_eq (by ring)

end

end SectionConjecture.LogBound.ScalarSteps
