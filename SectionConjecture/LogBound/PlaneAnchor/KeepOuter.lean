import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Moving near the two ends of a nodal collar

In local coordinates the projection is UV. To change fibre while
preserving the larger coordinate, change only the smaller one.
Only a germ off the node on the central fibre is asserted.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Filter Topology

variable {X : Type} [TopologicalSpace X]

/-- Retain the larger coordinate, breaking a tie arbitrarily. -/
def keepOuter (e : OpenPartialHomeomorph X (ℂ × ℂ)) (z : X × ℂ) : X :=
  let q := e z.1
  e.symm (if ‖q.1‖ < ‖q.2‖ then (z.2 / q.2, q.2) else (q.1, z.2 / q.1))

/-- This local formula lifts the projection and fixes points already
over the new parameter. -/
theorem keepOuter_near (e : OpenPartialHomeomorph X (ℂ × ℂ)) (π : X → ℂ)
    (prod : ∀ x ∈ e.source, π x = (e x).1 * (e x).2)
    {x : X} (hx : x ∈ e.source) (ht : π x = 0) (hne : e x ≠ 0) :
    ∀ᶠ z in 𝓝 (x, π x), ContinuousAt (keepOuter e) z ∧
      π (keepOuter e z) = z.2 ∧ (π z.1 = z.2 → keepOuter e z = z.1) := by
  -- the conclusion from a branch formula `G` that is taken throughout a neighbourhood
  have key (G : X × ℂ → ℂ × ℂ)
      (hG : ∀ᶠ z in 𝓝 (x, π x), z.1 ∈ e.source ∧ keepOuter e z = e.symm (G z) ∧
        ContinuousAt G z ∧ (G z).1 * (G z).2 = z.2 ∧ (π z.1 = z.2 → G z = e z.1))
      (hG0 : G (x, π x) = e x) :
      ∀ᶠ z in 𝓝 (x, π x), ContinuousAt (keepOuter e) z ∧
        π (keepOuter e z) = z.2 ∧ (π z.1 = z.2 → keepOuter e z = z.1) := by
    have hG0t : G (x, π x) ∈ e.target := by
      rw [hG0]
      exact e.map_source hx
    have htgt : ∀ᶠ z in 𝓝 (x, π x), G z ∈ e.target :=
      hG.self_of_nhds.2.2.1.preimage_mem_nhds (e.open_target.mem_nhds hG0t)
    filter_upwards [hG.eventually_nhds, hG, htgt] with z hzz hz hzt
    obtain ⟨hzs, hzk, hzc, hzp, hzf⟩ := hz
    refine ⟨?_, ?_, fun hπ => ?_⟩
    · exact ((e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hzt)).comp hzc).congr
        (hzz.mono fun w hw => hw.2.1.symm)
    · rw [hzk, prod _ (e.map_target hzt), e.right_inv hzt, hzp]
    · rw [hzk, hzf hπ, e.left_inv hzs]
  have hE : ContinuousAt (fun z : X × ℂ => e z.1) (x, π x) :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hx)).comp continuous_fst.continuousAt
  have hsrc : ∀ᶠ z in 𝓝 (x, π x), z.1 ∈ e.source :=
    continuous_fst.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx)
  -- off the node exactly one coordinate vanishes, so the norms are strictly ordered
  have hab : (e x).1 * (e x).2 = 0 := (prod x hx).symm.trans ht
  rcases mul_eq_zero.mp hab with ha | hb
  · -- the second coordinate is the larger one near `x`
    have hb : (e x).2 ≠ 0 := fun hb => hne (Prod.ext ha hb)
    have hlt : ∀ᶠ z in 𝓝 (x, π x), ‖(e z.1).1‖ < ‖(e z.1).2‖ := by
      refine hE.fst.norm.eventually_lt hE.snd.norm ?_
      show ‖(e x).1‖ < ‖(e x).2‖
      rw [ha, norm_zero]
      exact norm_pos_iff.mpr hb
    refine key (fun z => (z.2 / (e z.1).2, (e z.1).2)) ?_ (Prod.ext (by simp [ht, ha]) rfl)
    filter_upwards [hsrc, hlt] with z hzs hz
    have h2 : (e z.1).2 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
    have hc : ContinuousAt (fun w : X × ℂ => (e w.1).2) z :=
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds hzs)).comp
        continuous_fst.continuousAt).snd
    refine ⟨hzs, by simp only [keepOuter, ite_eq_left hz],
      (continuous_snd.continuousAt.div hc h2).prodMk hc, div_mul_cancel₀ _ h2,
      fun hπ => Prod.ext ?_ rfl⟩
    show z.2 / (e z.1).2 = (e z.1).1
    rw [← hπ, prod _ hzs, mul_div_cancel_right₀ _ h2]
  · -- the first coordinate is the larger one near `x`
    have ha : (e x).1 ≠ 0 := fun ha => hne (Prod.ext ha hb)
    have hlt : ∀ᶠ z in 𝓝 (x, π x), ‖(e z.1).2‖ < ‖(e z.1).1‖ := by
      refine hE.snd.norm.eventually_lt hE.fst.norm ?_
      show ‖(e x).2‖ < ‖(e x).1‖
      rw [hb, norm_zero]
      exact norm_pos_iff.mpr ha
    refine key (fun z => ((e z.1).1, z.2 / (e z.1).1)) ?_ (Prod.ext rfl (by simp [ht, hb]))
    filter_upwards [hsrc, hlt] with z hzs hz
    have h1 : (e z.1).1 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
    have hc : ContinuousAt (fun w : X × ℂ => (e w.1).1) z :=
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds hzs)).comp
        continuous_fst.continuousAt).fst
    refine ⟨hzs, by simp only [keepOuter, ite_eq_right (not_lt.mpr hz.le)],
      hc.prodMk (continuous_snd.continuousAt.div hc h1), ?_,
      fun hπ => Prod.ext rfl ?_⟩
    · show (e z.1).1 * (z.2 / (e z.1).1) = z.2
      rw [mul_comm]
      exact div_mul_cancel₀ _ h1
    · show z.2 / (e z.1).1 = (e z.1).2
      rw [← hπ, prod _ hzs, mul_div_cancel_left₀ _ h1]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
