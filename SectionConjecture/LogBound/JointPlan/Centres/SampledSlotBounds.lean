import SectionConjecture.LogBound.JointPlan.Centres.SampledPlaybackJets

/-!
# The four coordinate bounds for decay of the issued table

Choose the price of all basis conjugates and both possible times before
the scale. Perturbing an ideal point can increase its norm. The fixed
slot budget absorbs this increase without changing the exponent of k.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence Arith Groups PeriodBounds MarkedSystems
open PadicSchanuel Encoding EncodingParameters Filter Scales Coding PriceBounds MovingGates.Radial

variable {F : Type} [Field F] [NumberField F]

/-- A common budget for the basis, the ordinary time and a bounded arc time. -/
structure SampledSlotLimit (β θ : F) (T C : ℝ) : Prop where
  two : 2 ≤ C
  arc : max 1 T ≤ Real.exp C
  basis : ∀ τ : F →ₐ[ℚ] ℂ, ‖τ β‖ ≤ Real.exp C
  common : ∀ τ : F →ₐ[ℚ] ℂ, ‖τ θ‖ ≤ Real.exp C ∧ ‖(τ θ)⁻¹‖ ≤ Real.exp C

/-- One choice works for all embeddings of the coding field. -/
theorem sampled_slot_constant (β θ : F) (T : ℝ) : ∃ C, SampledSlotLimit β θ T C := by
  obtain ⟨D, bound⟩ := Finite.exists_le (fun τ : F →ₐ[ℚ] ℂ =>
    max ‖τ β‖ (max ‖τ θ‖ ‖(τ θ)⁻¹‖))
  let C := max 2 (max T D)
  have two : 2 ≤ C := le_max_left _ _
  have large : C ≤ Real.exp C :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have prices (τ : F →ₐ[ℚ] ℂ) :
      ‖τ β‖ ≤ Real.exp C ∧ (‖τ θ‖ ≤ Real.exp C ∧ ‖(τ θ)⁻¹‖ ≤ Real.exp C) := by
    rw [← max_le_iff, ← max_le_iff]
    exact (bound τ).trans ((le_max_of_le_right (le_max_right _ _)).trans large)
  refine ⟨C, two, ?_, fun τ => (prices τ).1, fun τ => (prices τ).2⟩
  exact (max_le ((by norm_num : (1 : ℝ) ≤ 2).trans two)
    (le_max_of_le_right (le_max_left _ _))).trans large

private theorem perturbed_slot_le {x z : ℂ} {C M : ℝ} (hC : 2 ≤ C) (hM : 1 ≤ M)
    (hz : ‖z‖ ≤ Real.exp M) (near : ‖x - z‖ ≤ 1) :
    ‖x‖ ≤ Real.exp (C * M) := by
  have h₁ := Real.one_le_exp (zero_le_one.trans hM)
  have h₂ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    ‖x‖ ≤ 1 + Real.exp M := (norm_le_norm_sub_add x z).trans (add_le_add near hz)
    _ ≤ Real.exp 1 * Real.exp M := by
      linarith [mul_le_mul_of_nonneg_right h₂ (Real.exp_pos M).le]
    _ ≤ Real.exp (C * M) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hC (zero_le_one.trans hM)]

section Marking

variable {V : FI} {K : Type} [Field K] [CharZero K] {N D : ℕ} [NeZero N]
    {g : EncodingParameters} {b θ : K} {L : Type} [Fintype L]
    {w : L → completedAt none} {c : L → ℕ+} {r : L → ℝ}

/-- The four norm hypotheses of `eventually_table_decay` for a powered sample.
Neither reciprocal point estimates nor a choice of logarithm is needed here. -/
theorem sampled_slot_bounds (B : Band) {k C s : ℝ} (hk : 1 ≤ k) (hC : 2 ≤ C)
    (arc : Bool) (M : ShutterRoots.Marking N D g b θ) (hb : b ≠ 0) (σ : K →+* completedAt none)
    (X : PointRoots.Sample V.α N σ w c r) (u t : ℂˣ)
    (time : ‖(t ^ N).val‖ ≤ Real.exp C) (basis : ‖σ b‖ ≤ Real.exp C)
    (p : V.α → ℂ) (point : ∀ i, ‖p i‖ ≤ Real.exp (k ^ (B.α + 10 * B.upper)))
    (near : ∀ i, ‖X.value i - p i‖ ≤ 1) (hu : ‖(u ^ N).val‖ ≤ Real.exp (-(k ^ s))) :
    let y := terminalValues (V := V) arc
      (M.values (V := V) hb σ (X.roots (RingHom.id ℂ)) u t)
    ‖(y (.inr 0)).val‖ ≤ Real.exp C ∧ ‖(y (.inl (.inr ()))).val‖ ≤ Real.exp C ∧
    (∀ i, ‖(y (.inl (.inl i))).val‖ ≤ Real.exp (C * k ^ (B.α + 10 * B.upper))) ∧
    ‖(y (.inr 2)).val‖ ≤ Real.exp (-(k ^ s)) := by
  intro y
  have price : 1 ≤ k ^ (B.α + 10 * B.upper) := by
    apply Real.one_le_rpow hk
    unfold Band.α Band.upper
    linarith [B.gamma.1, B.gamma.2]
  obtain ⟨_, value, _, _⟩ :=
    marking_terminal_slots (V := V) arc M hb σ (X.roots (RingHom.id ℂ)) u t
  refine ⟨time, (congrArg norm value).le.trans basis, fun i => ?_, hu⟩
  have eq : (y (.inl (.inl i))).val = X.value i := X.power (RingHom.id ℂ) i
  rw [eq]
  exact perturbed_slot_le hC price (point i) (near i)

end Marking

/-- At the common location the arithmetic test supplies both ideal point bounds. -/
theorem ordinary_slot_bounds {S : MarkedWires.Shape} {h d R : ℕ} {J : Ranks.Hodge h d R}
    {A : HodgeData S J} (p : Location A false) (hp : ∀ i, p.point i ≠ 0)
    {B : Band} {k e s : ℝ} (hk : 1 ≤ k) (adm : B.admits e s)
    (good : OrdinaryAt B k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding) :
    ∀ i, ‖p.point i‖ ≤ Real.exp (k ^ (B.α + 10 * B.upper)) ∧
      ‖(p.point i)⁻¹‖ ≤ Real.exp (k ^ s) := by
  intro i
  have eq : p.point i = A.jets.embedding (A.jets.ordinary i) := rfl
  have hn : A.jets.ordinary i ≠ 0 := fun h => hp i (by rw [eq, h, map_zero])
  obtain ⟨forward, back⟩ := good.coordinates i hn
  rw [eq]
  exact ⟨forward, back.trans (Real.exp_le_exp.mpr
    (Real.rpow_le_rpow_of_exponent_le hk (B.admitted_common adm).height.le))⟩

set_option maxHeartbeats 400000 in
/-- The physical scalar comparison and decay estimates use the same terminal tuple.
The ordinary time uses its own embedding. Only the arc time needs a reciprocal bound. -/
theorem eventually_sampled_slot_bounds (B : Band) (q : Nat.Primes) (m n : ℕ)
    {G H : Hall} (r : Pass G H) {h : ℕ} (logs : Fin h → C(H.Mark, ℂ))
    {U : Set G.Mark} (comp : IsCompact U) {R : ℕ} (hR : 0 < R)
    {β θ₀ : F} {T₀ C : ℝ} (limit : SampledSlotLimit β θ₀ T₀ C) (hβ : β ≠ 0) :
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
        (p.theta = τ θ₀ ∨ (‖p.theta‖ ≤ max 1 T₀ ∧ ‖p.theta⁻¹‖ ≤ budget)) →
        (∀ i, ‖p.point i‖ ≤ Real.exp ((k : ℝ) ^ (B.α + 10 * B.upper)) ∧
          ‖(p.point i)⁻¹‖ ≤ budget) →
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
        PhysicalJetBounds R k y Y ∧
        ‖(y (.inr 0)).val‖ ≤ Real.exp C ∧ ‖(y (.inl (.inr ()))).val‖ ≤ Real.exp C ∧
        (∀ i, ‖(y (.inl (.inl i))).val‖ ≤ Real.exp (C * (k : ℝ) ^ (B.α + 10 * B.upper))) ∧
        ‖(y (.inr 2)).val‖ ≤ Real.exp (-((k : ℝ) ^ s)) := by
  have hn : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have grow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop C
  filter_upwards [hn.eventually (eventually_ge_atTop 1), hn.eventually grow,
    eventually_sampled_playback_jets B q m n r logs comp hR β hβ] with k hk large jets
  intro e s adm v hv S d J T W a ι card A budget arc p hp K _ _ N _ b θ M hb σ τ basis
    L _ w c g X u t ht hu time point x hx near y z Z Y mark
  have floor : 1 / 2 ≤ s := by linarith [(B.admitted_common adm).floor]
  have le : Real.exp C ≤ budget :=
    Real.exp_le_exp.mpr (large.trans (Real.rpow_le_rpow_of_exponent_le hk floor))
  have clock : ‖p.theta‖ ≤ Real.exp C ∧ ‖p.theta⁻¹‖ ≤ budget := by
    rcases time with h | h
    · rw [h]
      exact ⟨(limit.common τ).1, (limit.common τ).2.trans le⟩
    · exact ⟨h.1.trans limit.arc, h.2⟩
  have pts (i) : ‖p.point i‖ ≤ budget ∧ ‖(p.point i)⁻¹‖ ≤ budget :=
    ⟨(point i).1.trans (Real.exp_le_exp.mpr
      (Real.rpow_le_rpow_of_exponent_le hk (B.admitted_common adm).height.le)), (point i).2⟩
  obtain ⟨base, hbval, shut, clock', close, price⟩ :=
    jets e s adm v hv T W a ι card p hp M hb σ τ basis X u t ht hu
      ⟨clock.1.trans le, clock.2⟩ pts hx near mark
  refine ⟨base, hbval, shut, clock', close, price, ?_⟩
  exact sampled_slot_bounds (V := a.jets.pointVariables) B hk limit.two arc M hb σ X u t
    (by rw [ht]; exact clock.1) (by rw [basis]; exact limit.basis τ)
    p.point (fun i => (point i).1)
    (fun i => (near i).trans (Real.exp_le_one_iff.mpr (by linarith))) hu.le

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
