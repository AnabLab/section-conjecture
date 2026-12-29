import SectionConjecture.LogBound.JointPlan.Centres.TerminalValues
import SectionConjecture.LogBound.JointPlan.Centres.NearbyOutputLog
import SectionConjecture.LogBound.ShutterRoots.Endpoint
import SectionConjecture.LogBound.PointRoots.Sample

/-!
# Comparing the two powered factorial tuples on a physical leg

The ideal tuple uses the entire analytic point. The physical tuple
is the one read by the chosen marking on the perturbed sample. Use
the same ramp root and each location's own time root. On the full
arc both tuples have already reached the final shutter value one. Only the
point entries may change, on either leg.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters Arith
open Scales Coding PriceBounds MovingGates.Radial

variable (B : Band) (q : Nat.Primes) (m k : ℕ)
    {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {arc : Bool}
    {K : Type} [Field K] [CharZero K] {N : ℕ} [NeZero N] {β θ : K}

theorem sampledValues_stationary {A : HodgeData S H}
    (p : Location A arc) (hp : ∀ i, p.point i ≠ 0)
    (U : ShutterRoots.Marking N (multiplier q ⌊ramp B k⌋₊ ^ m)
      (code B true R R k) β θ) (hβ : β ≠ 0) (σ : K →+* ℂ)
    (X : A.jets.pointVariables.α → ℂˣ) (u t : ℂˣ) (ht : (t ^ N).val = p.theta) :
    let y := U.values (V := A.jets.pointVariables) hβ σ X u t
    let z := sampledValues B q m k p hp (Units.mk0 (σ β) ((map_ne_zero σ).mpr hβ)) (u ^ N)
    y (.inl (.inr ())) = z (.inl (.inr ())) ∧ ∀ j, y (.inr j) = z (.inr j) := by
  intro y z
  have base := U.base (V := A.jets.pointVariables) hβ σ X u t
  refine ⟨Units.ext (U.basis (V := A.jets.pointVariables) hβ σ X u t), fun j => ?_⟩
  apply Units.ext
  fin_cases j
  · exact ht
  · exact base.binary
  · rfl
  · exact eq_inv_of_mul_eq_one_right base.denominator
  · exact U.shutter (V := A.jets.pointVariables) hβ σ X u t
  · exact base.factorial

set_option maxHeartbeats 400000 in
/-- Supply the scalar inputs of `WireSide.eventually_physical_columns`
on either side. In particular the analytic time is not replaced by
the common time. The base point and the values of the perturbation
are those in `PointRoots.Sample`, before taking logarithms. -/
theorem physical_sampled_output (T W : FI) (a : HodgeData S H)
    (ι : a.jets.equationGenerators.α ↪ T.α) (p : Location (onColumns T W a ι) arc)
    (hp : ∀ i, p.point i ≠ 0)
    (U : ShutterRoots.Marking N (multiplier q ⌊ramp B k⌋₊ ^ m)
      (code B true R R k) β θ) (hβ : β ≠ 0) (σ : K →+* completedAt none)
    {L : Type} [Fintype L] {w : L → completedAt none} {e : L → ℕ+} {g : L → ℝ}
    (X : PointRoots.Sample a.jets.pointVariables.α N σ w e g)
    (u t : ℂˣ) (ht : (t ^ N).val = p.theta) (hu : ‖(u ^ N).val‖ ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) (inv : ∀ j, ‖(p.point j)⁻¹‖ ≤ Real.exp k)
    (near : ∀ j, ‖X.value j - p.point j‖ ≤ Real.exp (-(x + k)))
    (Z : OutputJets.output a.jets.pointVariables → ℂ) :
    let A := onColumns T W a ι
    let y := terminalValues (V := a.jets.pointVariables) arc
      (U.values (V := a.jets.pointVariables) hβ σ (X.roots (RingHom.id ℂ)) u t)
    let z := terminalValues (V := a.jets.pointVariables) arc
      (sampledValues (A := onColumns T W a ι) B q m k p hp (Units.mk0 (σ β) ((map_ne_zero σ).mpr hβ)) (u ^ N))
    let Y := nearbyOutputLog z y Z
    y (.inr 2) = z (.inr 2) ∧ y (.inr 5) = z (.inr 5) ∧
    y (A.outputCoordinates (.inr ())) = z (A.outputCoordinates (.inr ())) ∧
    ‖(z (.inr 2)).val‖ ≤ 1 ∧ (z (.inr 5)).val = ((code B true R R k).H : ℂ) ∧
    pointValues A z = p.point ∧ pointValues A y = X.value ∧
    (∀ j, ‖pointValues A y j - p.point j‖ ≤ Real.exp (-x)) ∧
    (∀ j, ‖Y j - Z j‖ ≤ Real.exp (-x)) ∧
    ((∀ j, Complex.exp (tatePeriod * Z j) = (z j).val) →
      ∀ j, Complex.exp (tatePeriod * Y j) = (y j).val) := by
  intro A y z Y
  obtain ⟨hb, raw⟩ := sampledValues_stationary (A := onColumns T W a ι) B q m k p hp U hβ σ (X.roots (RingHom.id ℂ)) u t ht
  have fixed (j : Fin 6) : y (.inr j) = z (.inr j) := by
    exact congrArg (fun a : ℂˣ => if j = 4 then (if arc then 1 else a) else a) (raw j)
  have point : pointValues A y = X.value := funext fun j => X.power (RingHom.id ℂ) j
  refine ⟨fixed 2, fixed 5, fixed 0, hu, rfl, rfl, point, ?_, ?_,
    fun hz j => nearbyOutputLog_exp z y Z j (hz j)⟩
  · intro j
    rw [point]
    exact (near j).trans (Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  · have stationary (j) (h : y j = z j) : ‖Y j - Z j‖ ≤ Real.exp (-x) := by
      rw [show Y j = Z j from nearbyOutputLog_fixed z y Z j h, sub_self, norm_zero]
      exact (Real.exp_pos _).le
    rintro ((j | ⟨⟩) | j)
    · refine nearbyOutputLog_sub_le z y Z (k := (k : ℝ)) hx (.inl (.inl j)) (inv j) ?_
      change ‖pointValues A y j - p.point j‖ ≤ _
      rw [point]
      exact near j
    · exact stationary _ hb
    · exact stationary _ (fixed j)

/-- Use the existing determination at the ideal mark and continue
back to the physical sample along the same marked leg. -/
theorem nearbyOutputLog_endpoints {A : HodgeData S H}
    (z y : A.outputVariables.α → ℂˣ) {P : Type*} [TopologicalSpace P] [PreconnectedSpace P]
    (a b : P) (F : Fin h → P → ℂ) (cont : ∀ j, Continuous (F j))
    (ha : ∀ j, Complex.exp (F j a) = (z (A.endpointSlot j)).val)
    (hb : ∀ j, Complex.exp (F j b) = (y (A.endpointSlot j)).val)
    (small : ∀ j s, ‖Complex.exp (F j s) / (z (A.endpointSlot j)).val - 1‖ < 1) :
    let Z := A.chosenOutputLog z (fun j => F j a)
    let Y := nearbyOutputLog z y Z
    (∀ i, Complex.exp (tatePeriod * Y i) = (y i).val) ∧
    ∀ j, tatePeriod * Y (A.endpointSlot j) = F j b := by
  intro Z Y
  exact ⟨fun i => nearbyOutputLog_exp z y Z i (A.chosenOutputLog_exp z (fun j => F j a) ha i),
    fun j => nearbyOutputLog_through z y Z (A.endpointSlot j) a b (F j) (cont j)
      (A.chosenOutputLog_endpoint z (fun j => F j a) j) (ha j) (hb j) (small j)⟩

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
