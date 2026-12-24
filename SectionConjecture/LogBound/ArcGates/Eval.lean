import SectionConjecture.LogBound.ArcGates.Monomials

/-!
# Convergence of the arc gates at a receiver

Bridge item (1) for the evaluation of the two final arc gates (`#542`, R5): the gate and the
gate back converge absolutely at every point strictly inside the polydisc of the slopes that pay
for them, at every place. This is what `Puiseux.evalM` needs.

* `absoluteM_of_quote`: a matrix with a quote at slopes `h` and pole `0` converges absolutely
  at every `z` with `‖z_j‖ ≤ rad e r j` for some `r > h` (openai/math `Guard.absolute`);
  `absoluteM_of_lt` with the strict inequality `‖z_j‖ < rad e h j` instead.
* `absoluteM_arcGateOne`, `absoluteM_arcGateTwo`: at a place where the slopes `h` satisfy the
  per-place hypotheses of `stored_arcGateOne_of_ramp` (marked monomials, centres, slope in `t`
  and the ramp slope), `T₁`, `T₂` and the gates back converge at every point strictly inside
  the polydisc of `h`. At the chosen prime the slope in `t` is `0`, so this allows `t = θ` for
  every `θ` with `‖σ θ‖ < 1`.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open ScalarGates
open Equiv (Perm)

set_option autoImplicit false

variable {J K : Type} [Fintype J] [Field K]

/-! ### Convergence from a quote -/

section Quote

variable {X Y : Type} [Fintype X] [Fintype Y] {e : J → ℕ+} {v : Option Nat.Primes}
  {σ : K →+* completedAt v} {h : J → ℝ} {b : ℝ} {M : Matrix X Y (Puiseux J K)}

/-- **Convergence from a quote.** A matrix with a quote at slopes `h` and pole `0` converges
absolutely at every point of the polydisc of radii `rad e r` for slopes `r > h`. -/
theorem absoluteM_of_quote (H : Quote e v σ h 0 b M) {r : J → ℝ} (hr : ∀ j, h j < r j)
    {z : J → completedAt v} (hz : ∀ j, ‖z j‖ ≤ rad e r j) : AbsoluteM σ z M :=
  H.bulk.guard.absolute H.pole ⟨hz, fun _ hj => absurd hj (lt_irrefl 0)⟩ hr

omit [Fintype J] [Field K] in
/-- A point strictly inside the polydisc of the slopes `h` lies in the closed polydisc of
some strictly larger slopes. -/
theorem exists_rad_of_lt (e : J → ℕ+) {h : J → ℝ} {F : Type*} [NormedField F] {z : J → F}
    (hz : ∀ j, ‖z j‖ < rad e h j) : ∃ r : J → ℝ, (∀ j, h j < r j) ∧ ∀ j, ‖z j‖ ≤ rad e r j := by
  classical
  refine ⟨fun j => if z j = 0 then h j + 1 else -(((e j : ℕ) : ℝ) * log ‖z j‖), fun j => ?_,
    fun j => ?_⟩
  · have he : (0 : ℝ) < ((e j : ℕ) : ℝ) := by positivity
    dsimp only
    split_ifs with h0
    · linarith
    · have hpos : 0 < ‖z j‖ := norm_pos_iff.2 h0
      have hlt := hz j
      rw [rad, ← log_lt_log_iff hpos (exp_pos _), log_exp] at hlt
      have h1 : h j / ((e j : ℕ) : ℝ) < -log ‖z j‖ := by linarith
      rw [div_lt_iff₀ he] at h1
      linarith
  · rw [rad]
    split_ifs with h0
    · rw [h0, norm_zero]
      exact (exp_pos _).le
    · have he : ((e j : ℕ) : ℝ) ≠ 0 := by positivity
      have hpos : 0 < ‖z j‖ := norm_pos_iff.2 h0
      rw [neg_div, neg_neg, mul_div_cancel_left₀ _ he, exp_log hpos]

/-- **Convergence strictly inside the polydisc of the slopes.** -/
theorem absoluteM_of_lt (H : Quote e v σ h 0 b M) {z : J → completedAt v}
    (hz : ∀ j, ‖z j‖ < rad e h j) : AbsoluteM σ z M := by
  obtain ⟨r, hr, hz'⟩ := exists_rad_of_lt e hz
  exact absoluteM_of_quote H hr hz'

end Quote

/-! ### The two final arc gates at one place -/

section Arc

variable {L : Type} [Fintype L] [CharZero K] {N : ℕ} [NeZero N]
  {A Λ : Type} [Fintype A] [DecidableEq A] [Fintype Λ] [DecidableEq Λ]
  {e : L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : L → ℝ} (hh : 0 ≤ h)
  (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
  {P : (A × ZMod N → ZMod N) → Perm Λ} (d : ℕ)
  (hdiff : ∀ χ, projector ζ P χ ≠ 0 →
    ∀ a, Radicals.cyclicDifference^[d] (fun b => χ (a, b)) = 0)
  (T : (Unit → ZMod N) → Perm Λ)
  (u : L) {i : A → L → ℤ} (hi : ∀ a, 0 ≤ i a) (x : J → K) {b : A → J → ℤ} {B : J → ℝ}
  {deg : A → ℕ} {r₀ W : ℝ} (hr₀ : 0 < r₀) (hr : ∀ a, r₀ ≤ rampDeg e u (i a))
  (hb : ∀ a j, |(b a j : ℝ)| ≤ rampDeg e u (i a) * B j)
  (hdeg : ∀ a, (deg a : ℝ) ≤ W * rampDeg e u (i a))
  [DecidableEq L] {t : L} {θ ρ c₂ : K} (hρ : ρ ≠ 0) (h1 : 1 + θ ≠ 0) (hc₂ : c₂ ≠ 0)
  (ht : 10 * wild v N + log ‖σ (1 + θ)⁻¹‖ ≤ h t)
  (hu : rampSlope v N d r₀ W (digitEnvelope B x σ) (arcCentreBound N c₂ ρ v σ) ≤ h u)
  {z : L → completedAt v} (hz : ∀ j, ‖z j‖ < rad e h j)
include hh hζ hdiff hi hr₀ hr hb hdeg h1 ht hu hz

/-- **`T₁` and the gate back converge** at every point strictly inside the polydisc of slopes
`h` that pay for them at the place (the per-place hypotheses of `stored_arcGateOne_of_ramp`). -/
theorem absoluteM_arcGateOne :
    AbsoluteM σ z (arcGate D ζ P T (fun a => arcMon (i a) x (b a)) deg (twoCentre c₂ hc₂)
        (midCentre e t N θ ρ hρ)) ∧
      AbsoluteM σ z (arcGate D ζ P T (fun a => arcMon (i a) x (b a)) deg
        (midCentre e t N θ ρ hρ) (twoCentre c₂ hc₂)) := by
  have hmon := fun a => based_arcMon_of_rampDeg (hi a) hr₀ (hr a) x (b a)
  have Hmon := fun a => bill_arcMon e σ hh (hi a) u x (hb a)
  have H2 := bill_constUnit (J := L) (e' := e) (v := v) (σ := σ) (h' := h) c₂ hc₂
  have Hm := bill_wMidRoot (e := e) (t := t) N θ ρ hρ h1 ht
  have hβ2 := fun a => rootCost_ge_of_rampSlope hr₀ (hr a) (hdeg a)
    (arcCentreBound_two N c₂ ρ v σ) (arcCentreBound_nonneg N c₂ ρ v σ) hu
  have hβm := fun a => rootCost_ge_of_rampSlope hr₀ (hr a) (hdeg a)
    (arcCentreBound_mid N c₂ ρ v σ) (arcCentreBound_nonneg N c₂ ρ v σ) hu
  exact ⟨absoluteM_of_lt (quote_arcGate hζ d hdiff T D hmon Hmon le_rfl H2.1 H2.2 Hm.1 hβ2 hβm) hz,
    absoluteM_of_lt (quote_arcGate hζ d hdiff T D hmon Hmon le_rfl Hm.1 Hm.2 H2.1 hβm hβ2) hz⟩

/-- **`T₂` and the gate back converge** under the same per-place hypotheses. -/
theorem absoluteM_arcGateTwo :
    AbsoluteM σ z (arcGate D ζ P T (fun a => arcMon (i a) x (b a)) deg
        (midCentre e t N θ ρ hρ) oneCentre) ∧
      AbsoluteM σ z (arcGate D ζ P T (fun a => arcMon (i a) x (b a)) deg oneCentre
        (midCentre e t N θ ρ hρ)) := by
  have hmon := fun a => based_arcMon_of_rampDeg (hi a) hr₀ (hr a) x (b a)
  have Hmon := fun a => bill_arcMon e σ hh (hi a) u x (hb a)
  have H1 : Bill e v σ h 0 0 ((oneCentre (L := L) (K := K)).root : Puiseux L K) := by
    simpa [oneCentre] using (bill_one (e := e) (v := v) (σ := σ) (h := h))
  have H1' : Bill e v σ h 0 0
      (((oneCentre (L := L) (K := K)).root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) := by
    simpa [oneCentre] using (bill_one (e := e) (v := v) (σ := σ) (h := h))
  have Hm := bill_wMidRoot (e := e) (t := t) N θ ρ hρ h1 ht
  have hβ1 := fun a => rootCost_ge_of_rampSlope hr₀ (hr a) (hdeg a)
    (arcCentreBound_one N c₂ ρ v σ) (arcCentreBound_nonneg N c₂ ρ v σ) hu
  have hβm := fun a => rootCost_ge_of_rampSlope hr₀ (hr a) (hdeg a)
    (arcCentreBound_mid N c₂ ρ v σ) (arcCentreBound_nonneg N c₂ ρ v σ) hu
  exact ⟨absoluteM_of_lt (quote_arcGate hζ d hdiff T D hmon Hmon le_rfl Hm.1 Hm.2 H1 hβm hβ1) hz,
    absoluteM_of_lt (quote_arcGate hζ d hdiff T D hmon Hmon le_rfl H1 H1' Hm.1 hβ1 hβm) hz⟩

end Arc

end

end SectionConjecture.LogBound.ArcGates
