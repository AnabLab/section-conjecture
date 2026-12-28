import SectionConjecture.LogBound.JointPlan.Centres.PlaybackLogChange
import SectionConjecture.LogBound.JointPlan.Centres.TerminalLogBounds
import SectionConjecture.LogBound.JointPlan.Centres.PhysicalSampledOutput

/-!
# Playback bounds on the actual marked tuples

Use the logarithm at the ideal mark and continue it to the perturbed
tuple. The time root may differ on the two legs. The basis, shutter
and denominator are read directly from the physical marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence Arith Groups PeriodBounds MarkedSystems
open PadicSchanuel Encoding EncodingParameters Filter Scales Coding PriceBounds MovingGates.Radial

section Slots

variable {V : FI} {K : Type} [Field K] [CharZero K] {N D : ℕ} [NeZero N]
    {g : EncodingParameters} {β θ : K}

/-- The terminal shutter affects only its own slot. -/
theorem marking_terminal_slots (arc : Bool) (M : ShutterRoots.Marking N D g β θ)
    (hb : β ≠ 0) (σ : K →+* ℂ) (X : V.α → ℂˣ) (u t : ℂˣ) :
    let y := terminalValues (V := V) arc (M.values (V := V) hb σ X u t)
    OutputJets.Base D g.H (fun i => (y i).val) ∧
      (y (.inl (.inr ()))).val = σ β ∧ (y (.inr 4)).val = (if arc then 1 else 2) ∧
      (y (.inr 0)).val = (t ^ N).val := by
  intro y
  let raw := M.values (V := V) hb σ X u t
  refine ⟨terminalValues_base arc raw (M.base (V := V) hb σ X u t),
    M.basis (V := V) hb σ X u t, ?_, rfl⟩
  have h : y (.inr 4) = if arc then 1 else raw (.inr 4) := rfl
  rw [h]
  by_cases ha : arc = true
  · simp [ha]
  · simp only [ite_eq_right ha]
    exact M.shutter (V := V) hb σ X u t

end Slots

set_option maxHeartbeats 400000 in
/-- The cutoff precedes the choice of shutter, lift and perturbation.
Only the ideal logarithm needs to be identified at the marked return. -/
theorem eventually_sampled_playback_jets (B : Band) (q : Nat.Primes) (m n : ℕ)
    {G H : Hall} (r : Pass G H) {h : ℕ} (logs : Fin h → C(H.Mark, ℂ))
    {U : Set G.Mark} (comp : IsCompact U) {R : ℕ} (hR : 0 < R)
    {F : Type} [Field F] [NumberField F] (β : F) (hβ : β ≠ 0) :
    ∀ᶠ k : ℕ in atTop, ∀ e s, B.admits e s → ∀ v ∈ U,
      ∀ {S : MarkedWires.Shape} {d : ℕ} {J : Ranks.Hodge h d R}
        (T W : FI) (a : HodgeData S J) (ι : a.jets.equationGenerators.α ↪ T.α),
      Nat.card a.jets.pointVariables.α = n →
      let A := onColumns T W a ι
      let budget := Real.exp ((k : ℝ) ^ s)
      ∀ {arc : Bool} (p : Location A arc) (hp : ∀ i, p.point i ≠ 0)
        {K : Type} [Field K] [CharZero K] {N : ℕ} [NeZero N] {b θ : K}
        (M : ShutterRoots.Marking N (multiplier q ⌊ramp B k⌋₊ ^ m) (code B true R R k) b θ)
        (hb : b ≠ 0) (σ : K →+* completedAt none) (τ : F →ₐ[ℚ] ℂ), σ b = τ β →
      ∀ {L : Type} [Fintype L] {w : L → completedAt none} {c : L → ℕ+} {g : L → ℝ}
        (X : PointRoots.Sample a.jets.pointVariables.α N σ w c g) (u t : ℂˣ),
        (t ^ N).val = p.theta → ‖(u ^ N).val‖ = Real.exp (-((k : ℝ) ^ s)) →
        (‖p.theta‖ ≤ budget ∧ ‖p.theta⁻¹‖ ≤ budget) →
        (∀ i, ‖p.point i‖ ≤ budget ∧ ‖(p.point i)⁻¹‖ ≤ budget) →
      ∀ {x : ℝ}, 1 ≤ x → (∀ i, ‖X.value i - p.point i‖ ≤ Real.exp (-(x + k))) →
        let y := terminalValues (V := a.jets.pointVariables) arc
          (M.values (V := a.jets.pointVariables) hb σ (X.roots (RingHom.id ℂ)) u t)
        let z := terminalValues (V := a.jets.pointVariables) arc
          (sampledValues (A := A) B q m k p hp (Units.mk0 (σ b) ((map_ne_zero σ).mpr hb)) (u ^ N))
        let Z := A.chosenOutputLog z (fun j => logs j (r.lift v))
        let Y := nearbyOutputLog z y Z
        (∀ i, Complex.exp (tatePeriod * Z i) = (z i).val) →
        OutputJets.Base (multiplier q ⌊ramp B k⌋₊ ^ m) (code B true R R k).H
          (fun i => (y i).val) ∧
        (y (.inl (.inr ()))).val = τ β ∧ (y (.inr 4)).val = (if arc then 1 else 2) ∧
        (y (.inr 0)).val = p.theta ∧ (∀ i, ‖Y i - Z i‖ ≤ Real.exp (-x)) ∧
        PhysicalJetBounds R k y Y := by
  filter_upwards [eventually_ge_atTop 1, eventually_physical_jets B n R,
    eventually_terminal_logs B q m r logs comp hR β hβ] with k hk estimate terminal
  intro e s adm v hv S d J T W a ι card A budget arc p hp K _ _ N _ b θ M hb σ τ basis
    L _ w c g X u t ht hu time point x hx near y z Z Y mark
  have eq : Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ) =
      Units.mk0 (σ b) ((map_ne_zero σ).mpr hb) := Units.ext basis.symm
  obtain ⟨units, _, bound⟩ :=
    terminal e s adm v hv T W a ι p hp τ (u ^ N) hu time point
  rw [eq] at units bound
  have hr : ‖(u ^ N).val‖ ≤ 1 := by
    rw [hu]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hs : s ≤ 1 := adm.2.2.trans (by unfold Band.δ; linarith [B.positive])
  have inv (i) : ‖(p.point i)⁻¹‖ ≤ Real.exp k :=
    (point i).2.trans (Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le hk' hs))
  obtain ⟨_, _, _, _, _, _, _, _, close, _⟩ :=
    physical_sampled_output B q m k T W a ι p hp M hb σ X u t ht hr hx inv near Z
  obtain ⟨base, val, shut, clock⟩ := marking_terminal_slots (V := a.jets.pointVariables)
    arc M hb σ (X.roots (RingHom.id ℂ)) u t
  refine ⟨base, val.trans basis, shut, clock.trans ht, close,
    estimate adm (V := a.jets.pointVariables) card z y Z units bound mark ?_ base⟩
  exact fun i => (close i).trans (Real.exp_le_one_iff.mpr (by linarith))

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
