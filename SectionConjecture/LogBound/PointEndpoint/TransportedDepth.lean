import SectionConjecture.LogBound.PointEndpoint.ChartDepthGain
import SectionConjecture.LogBound.TraceCharts.PairPrice

/-!
# Prescribed depths at the transported scalar chart

The change of the coding field preserves support. The post-substitution
main slope pays every free coordinate before the actual angular reading.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointEndpoint

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open MovingGates MarkedCharts TraceCharts
open scoped Classical

variable {J : Type} [Fintype J]

/-- Use with either main-slope bound from Axes.eventual_pair_price
at b₀ = t₀ = 1. Only the coordinates where an actual deep circle
is prescribed are called on to supply the gain. -/
theorem held_deep (d : Axes J) (e : J → ℕ+) (G : Ink J) (o : Emb qbar)
    (W : J → ℝ) (phase : J → Circle) (σ κ : ℂ) (C k : ℝ)
    (hs : G.s o ≤ k)
    (strict : ∀ j, ‖holdSample d σ κ (tint e W phase) j‖ < rad e (G.h o) j) :
    ∃ h : J → ℝ, (∀ j, ‖holdSample d σ κ (tint e W phase) j‖ ≤ rad e h j) ∧
      (∀ j, G.h o j ≤ h j) ∧
      ∀ j ∈ d.free, (C + 1) * k ≤ W j → C * k + G.h o j ≤ h j := by
  obtain ⟨h, hz, free, le⟩ := held_depths d e (G.h o) W phase σ κ strict
  refine ⟨h, hz, le, fun j hj hu => ?_⟩
  rw [free j hj]
  linarith only [hu, (G.hs o j).trans hs]

namespace Chart

open MovingGates.Radial MovingGates.Radial.Ground

variable {K T : Type} [Field K] {N : ℕ} {φ : K →+* qbar}
    {d : Axes J} {E : IntermediateField ℚ qbar} {C : ℝ}
    {F V D₀ : Type} [Field F] {ψ : F →+* qbar}
    {v : Emb qbar} {p : Nat.Primes} {b : ℕ} {U : Rule ψ v p b}
    [Fintype D₀] {a : ℕ} {H L : ℝ} {w : V → ℕ} {c : ℕ}
    {P : Ground.Chart ψ V D₀ a H L} {y : D₀ → Small ψ v U.t b}
    {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] {hE : ∀ x, ψ x ∈ E}
    {eA : A → ℕ+} {e : J → ℕ+} {t : A} {r : X → A} {n : ℕ} {slot : X → V}
    {δ : Y → J} {hd : ∀ i, δ i ∈ d.free}

/-- Apply this to the arc of the actual paired price, including the
chosen conjugation of the input coefficients. -/
theorem transported_arc_gain (χ : qbar →+* qbar)
    (D : PointEndpoint.Chart T φ
      ((Axes.arc U w c P y E eA e t r n slot δ hE hd).transport χ).subst N)
    {g h : A ⊕ J → ℝ} (hC : 0 ≤ C) (ht : g (.inl t) ≤ h (.inl t))
    (hr : ∀ i, C + g (.inl (r i)) ≤ h (.inl (r i)))
    (hδ : ∀ i, C + g (.inr (δ i)) ≤ h (.inr (δ i)))
    (x : T) (i : A ⊕ J → ℤ) (hi : i ∈ (D.motion x).support)
    (hm : ∃ j, j ≠ Sum.inl t ∧ i j ≠ 0) :
    C + depth (Sum.elim eA e) g i ≤ depth (Sum.elim eA e) h i := by
  let u := Axes.arc U w c P y E eA e t r n slot δ hE hd
  have hg (j : X ⊕ Y) : DepthGain (Sum.elim eA e) (h - g) {Sum.inl t} C (u.val j) := by
    cases j with
    | inl j =>
      exact DepthGain.corrected (t := Sum.inl t) (b := Sum.inl (r j)) n
        (U.increment w c P y (slot j)) (Set.mem_singleton _) (sub_nonneg.mpr ht)
        (le_sub_iff_add_le.mpr (hr j)) hC
    | inr j =>
      have hc : C ≤ (h - g) (.inr (δ j)) := le_sub_iff_add_le.mpr (hδ j)
      exact DepthGain.powered (Sum.inr (δ j)) (hC.trans hc) (.inr hc)
  have hs : DepthGain (Sum.elim eA e) (h - g) {Sum.inl t} C (D.motion x) := by
    refine D.motion_depthGain (fun j a ha => ?_) x
    change a ∈ (up χ (u.val j)).support at ha
    rw [support_up] at ha
    exact hg j a ha
  exact hs.discount i hi hm

end Chart
end SectionConjecture.LogBound.PointEndpoint
