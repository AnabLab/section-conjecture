import SectionConjecture.LogBound.PriceChange.Installation
import SectionConjecture.LogBound.PriceChange.TerminalModes
import SectionConjecture.LogBound.PriceChange.EndpointFee

/-!
# Charging the marked terminal path on all scalar pages

Trcal 449–495, trchoice 425–438 and Proof-OrdinaryRun §§1–3.
Take the sum of the marked scalar estimates before the RMS over
the markings. Only the initial and final turned points need a
comparison with the installed scalar points.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.DiagramBounds PriceChange PriceBounds ScalarSteps

namespace PriceChange.TerminalBudget.Schedule

variable {k : ℝ} (c : GateScale k) {L : ℕ} (orders : SharedOrders k L) (r : ℕ)
    (Y : ThermalReg c.pod.W.thermalScale) {E : Type} {m : ℕ}

local notation "H₀" n:max => Safe.post (transportModes c orders r n)

/-- Index the turned vertices in the same order as the tag list,
with the latest target first. The intermediate turned point of
each pair is shared, as in `RawMotor.marked_transport_stable`. -/
theorem gate_dist [InterpolationSystem] (g : E → (H₀ 0 ◇ Y ⇝ H₀ 0 ◇ Y))
    (t : Fin (m + 1) → E) (x : Fin (m + 2) → Stable (Cell c.pod.W) Y)
    (fee : Fin (m + 1) → ℝ)
    (step : ∀ j, dist (run (g (t j)) (basePt (H₀ 0) ⊠ x j.succ))
      (basePt (H₀ 0) ⊠ x j.castSucc) ≤ fee j) :
    dist (run (gate c orders r Y g t) (basePt (H₀ m) ⊠ x (Fin.last (m + 1))))
      (basePt (H₀ m) ⊠ x 0) ≤ ∑ j, fee j := by
  induction m with
  | zero =>
    rw [gate, Fin.sum_univ_one]
    exact step 0
  | succ m ih =>
    rw [gate, Fin.sum_univ_succ, add_comm (fee 0)]
    have ht := ih (Fin.tail t) (Fin.tail x) (Fin.tail fee) (fun j => step j.succ)
    exact Physical.follow_dist _ _ ht (step 0)

/-- Set one tolerance for all the scalar estimates before the
signal level is chosen. The bound includes every fresh mode. -/
theorem fraction (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ k : ℝ, 2 ≤ k → ∀ r : ℕ,
      (∑ _ : Fin (m + 1), 3 * 10^6 * (signal k (r + 3) * ρ)) ≤ δ * signal k r := by
  have hm : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨ρ, hp, hρ⟩ := exists_fraction (div_pos hδ hm)
  refine ⟨ρ, hp, fun k hk r => ?_⟩
  refine le_trans (b := ∑ _ : Fin (m + 1), δ / ((m + 1 : ℕ) : ℝ) * signal k r)
    (Finset.sum_le_sum fun _ _ => hρ k hk r) (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_div_cancel₀ _ hm.ne']

end PriceChange.TerminalBudget.Schedule

namespace SeedEstimates.ArchSlice.MarkedArray.Installation

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open Window HodgeBounds.FourierGates Pitch.Stock SurfaceEnergy.JetCost
open Construction JointPlan Flags VolumeComparison ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open BoundaryCosts.Physical Seating Arena SeedCompilation Transport Adapter
open Schanuel.ThermalPrice PeriodBounds.ExactCosts Arith Flags.PhaseTests
open Plant.Readings (count)
open scoped Alphabet Classical Grid

local instance distanceSky : InterpolationSystem := recovery.sky

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    {v : MarkedArray a ι w η J α e G M entry} {i : Request h d × Test}
    {r n N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}

variable (s : Installation v i r n N X β ξ)

local notation "H₀" => Safe.post (transportModes a.c s.orders r 0)
private abbrev scalarPage (j : Fin (count Γ m i)) : ThermalReg a.c.pod.W.thermalScale :=
  (s.group.v j).Y.post

local notation "Y₀" j:max => scalarPage s j

open PriceChange.TerminalBudget

set_option maxHeartbeats 400000 in
/-- The RMS hypothesis of `Installation.source` from the individual
transport estimates. Only the two outer endpoints contribute to the
calibration error. `Schedule.fraction` pays the sum for a common choice
of the tolerances in the marked transport theorem. -/
theorem endpoint_of_steps {E : Type} (g : ∀ j, E → (H₀ ◇ Y₀ j ⇝ H₀ ◇ Y₀ j))
    (t : Fin (count Γ m i) → Fin (s.extra + 1) → E)
    (gate : ∀ j, s.gate j = Schedule.gate a.c s.orders r (Y₀ j) (g j) (t j))
    (x : ∀ j, Fin (s.extra + 2) → Stable (Cell a.c.pod.W) (Y₀ j))
    (fee : Fin (s.extra + 1) → ℝ)
    (steps : ∀ j l, dist (run (g j (t j l)) (basePt H₀ ⊠ x j l.succ))
      (basePt H₀ ⊠ x j l.castSucc) ≤ fee l)
    {δ : ℝ} (total : ∑ l, fee l ≤ δ * PeriodBounds.signal k r)
    (errors : Flags.rms (fun j => dist (s.A j).z.cell (x j (Fin.last (s.extra + 1))) +
      dist (x j 0) (s.A j).y.cell) ≤ (7 * ξ / 128 - δ) * PeriodBounds.signal k r) :
    Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r := by
  let sides (j : Fin (count Γ m i)) (b : Bool) := if b then x j 0 else x j (Fin.last (s.extra + 1))
  refine (displacement_rms (q := s.group) (V := fun j => X (Plant.Readings.entry Γ m i j).1)
    s.A (fun _ => s.H) sides s.gate (fee := ∑ l, fee l) ?_).trans ?_
  · intro j
    rw [gate]
    exact Schedule.gate_dist a.c s.orders r (Y₀ j) (g j) (t j) (x j) fee (steps j)
  · refine (add_le_add errors total).trans_eq ?_
    rw [sub_mul, sub_add_cancel]

end SeedEstimates.ArchSlice.MarkedArray.Installation

end
end SectionConjecture.LogBound
