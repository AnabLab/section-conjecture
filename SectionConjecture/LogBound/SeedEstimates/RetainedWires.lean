import SectionConjecture.LogBound.TraceCharts.RetainedInputs
import SectionConjecture.LogBound.PriceChange.IssuedRoles
import SectionConjecture.LogBound.MovingGates.ChartCost
import SectionConjecture.LogBound.MovingGates.LeastSlope

/-!
# The passive margin at the retained wire depths

Trmark 119–174 and trperiod 982–1013. Reserve the displacement depth
once on the common chart. Use the actual orders on both wires at any
phase, even after the active axes are reset. The measured embedding,
jet targets and slot map may all be chosen after the threshold.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open MovingGates Radial Ground LocalSplitting Specialize TraceCharts
open PriceChange.RoleSlots Filter Real
open scoped Classical

/-- A measured displacement estimate at all angles on the original wire.
The slope is the same one used by the issued substitution. -/
def PassiveAt {S : Bottom} {W : Coords S} {J I : Type} [Fintype J] [Fintype I]
    {d : Axes J} {E : IntermediateField ℚ qbar}
    (v : Axes.Inputs d E I) (f : Axes.Increments W I)
    (e : J → ℕ+) (depth : J → ℝ) (τ : qbar →+* ℂ) (D : ℝ) : Prop :=
  ∃ hf : f.Feasible, ∀ θ : J → Circle,
    Within (Emb.ofCompleted none τ) (tint e depth θ) v
      (chartDepth I (hf.lowest (Emb.ofCompleted none τ)) D)

variable {p : Nat.Primes} {F : Type} [Field F] {φ : F →+* qbar} {v : Emb qbar} {b : ℕ}
  (U : Rule φ v p b) (c N : ℕ) {K L D u t : ℝ}

set_option maxHeartbeats 400000 in
/-- One height cutoff for the prices of the two inverse charts and
the extra slope of the transported jet. The linear and time floors
are fixed before the wire, mode, angles or measured embedding. -/
theorem passive_at_wires (hK : 0 ≤ K) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hu : 0 < u) (ht : 0 < t) :
    ∀ᶠ k : ℝ in atTop, ∀ (d : Depths) (s : ℝ),
      u ≤ d.time.val → u ≤ d.delta.val → u ≤ d.error.val → t ≤ d.a →
      ∀ {Δ Z V : Type} [Fintype Δ] [Fintype Z] {a : ℕ} {H : ℝ}
        (weight : V → ℕ) (P : Chart φ V Z a H L) (y : Z → Small φ v U.t b)
        (slot : Δ → V) (E E' : IntermediateField ℚ qbar) (hE : ∀ x, φ x ∈ E)
        (q : Orders) (τ : qbar →+* ℂ) (χ : qbar →+* qbar)
        {S S' : Bottom} {W : Coords S} {W' : Coords S'}
        (f : Axes.Increments W (Δ ⊕ Δ)) (g : Axes.Increments W' Δ)
        (hf : f.Feasible) (hg : g.Feasible),
        Fintype.card (Δ ⊕ Δ) ≤ N → Fintype.card Z ≤ N →
        hf.lowest (Emb.ofCompleted none τ) ≤ K → hg.lowest (Emb.ofCompleted none τ) ≤ K →
        let e := q.common ∘ (wire (Δ := Δ))
        PassiveAt ((Axes.arc U weight c P y E q.extra e none some ⌊k ^ 2⌋₊ slot
          Sum.inr hE wire_free).transport χ) f (Sum.elim q.extra e) (d.arc k s ∘ arcWire) τ D ∧
        PassiveAt (Axes.common E' e Sum.inr wire_free) g e (d.common k s ∘ wire) τ D := by
  let A := LocalPrice.chartCost p c N K (L + U.D)
  have hA : 0 ≤ A := LocalPrice.chartCost_nonneg hK (add_nonneg hL U.nonneg)
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hB : 0 ≤ 2 * A + D + 1 + log 4 := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    LocalPrice.below_power 1 hB hu (lt_min ht one_pos)] with k hk high
  intro d s time delta err ha Δ Z V _ _ a H weight P y slot E E' hE q τ χ S S' W W'
    f g hf hg hN hZ hF hG e
  let o := Emb.ofCompleted none τ
  let C := archRate p c (U.rate Z L)
  let B := A * (1 + log k) ^ 1
  let R := B + D + 1
  have hf₀ : C + hf.lowest o + geo (fun _ : Δ ⊕ Δ => 1) (fun _ => 1) ≤ B := by
    have h := LocalPrice.arc_cost_fixed (τ := τ) U c ⌊k ^ 2⌋₊ 1 hk hN hZ hF hL
    rw [LocalPrice.radial] at h
    exact h
  have hg₀ : (0 : ℝ) + hg.lowest o + geo (fun _ : Δ => 1) (fun _ => 1) ≤ B :=
    LocalPrice.common_cost (p := p) (c := c) (τ := τ) 1 hk
      ((Fintype.card_le_of_injective (Sum.inr : Δ → Δ ⊕ Δ) Sum.inr_injective).trans hN)
      hG (add_nonneg hL U.nonneg)
  have hC : 0 ≤ C := by
    have := U.rate_nonneg Z hL
    unfold C archRate
    positivity
  have h₁ : chartDepth (Δ ⊕ Δ) (hf.lowest o) D ≤ R := by
    unfold chartDepth R
    linarith only [hf₀, hC]
  have h₂ : chartDepth Δ (hg.lowest o) D ≤ R := by
    unfold chartDepth R
    linarith only [hg₀]
  have hCB : C ≤ B := by
    have aux := geo_nonneg (fun _ : Δ ⊕ Δ => 1) (h := fun _ => 1) (fun _ => one_pos)
    linarith only [hf₀, aux, hf.lowest.nonneg o]
  have hR : 0 ≤ R := by unfold R; linarith only [hCB, hC, hD]
  have bound : arcDepth C R ≤ u * k ^ min t 1 := by
    have rem := le_mul_of_one_le_right (show 0 ≤ D + 1 + log 4 by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (log_nonneg hk)) (n := 1))
    rw [arcDepth, max_eq_left hR]
    unfold R
    change C + (B + D + 1) + log 4 ≤ _
    unfold B at *
    linarith only [hCB, high, rem]
  have lin : u * k ^ min t 1 ≤ u * k := by
    simpa only [Real.rpow_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hk (min_le_right t 1)) hu.le
  have inputs := retained_inputs U weight c P y E hE q.extra e none some ⌊k ^ 2⌋₊ slot
    Sum.inr wire_free E' hL (Function.Embedding.refl _) (Function.Embedding.refl _)
    (Sum.elim q.extra e) e rfl rfl (d.arc k s ∘ arcWire) (d.common k s ∘ wire) R
    (bound.trans (mul_le_mul time (Real.rpow_le_rpow_of_exponent_le hk
      ((min_le_left t 1).trans ha)) (by positivity) d.time.property.le))
    (fun _ => bound.trans (lin.trans (mul_le_mul_of_nonneg_right err (by linarith))))
    (fun _ => bound.trans (lin.trans (mul_le_mul_of_nonneg_right delta (by linarith))))
    (fun _ => (show R ≤ arcDepth C R by unfold arcDepth; linarith [le_max_left R 0]).trans
      (bound.trans (lin.trans (mul_le_mul_of_nonneg_right delta (by linarith)))))
    τ χ
  exact ⟨⟨hf, fun θ => (inputs θ 1).1.lower h₁⟩, ⟨hg, fun θ => (inputs 1 θ).2.lower h₂⟩⟩

end SectionConjecture.LogBound.SeedEstimates
