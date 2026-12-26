import SectionConjecture.LogBound.PointEndpoint.Relative

/-!
# Price for a nonconstant endpoint

Trchoice 46–60 and Proof-Displacement §§2–4. Charge the Taylor
coefficients at the original arguments. A discount on their images
pays for both division by the centre and the wild part of the order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointEndpoint

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real
open PointRoots MovingGates LocalSplitting
open scoped Classical

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : Subst I J qbar) (v : Emb qbar)
    {e : J → ℕ+} {g : J → ℝ} {C : ℝ} {N : ℕ}

/-- The required discount on the unnormalized increment. -/
def discount (N : ℕ) (c : qbar) : ℝ :=
  max 0 (10 * wild v.base N + log ‖v.cHom c⁻¹‖)

theorem bill_relative (hs : s.moved = Finset.univ)
    (f : Puiseux I qbar) (hn : ∀ i ∈ f.support, 0 ≤ i) (h₀ : f.coeff 0 ≠ 0)
    (hc : 0 ≤ C)
    (hf : ∀ i ∈ f.support, i ≠ 0 → v.abv (f.coeff i) ≤ exp (C * ∑ j, (i j : ℝ)))
    (hU : ∀ j, Bill e v.base v.cHom g 0
      (-(displacementSlope I v C (discount v N (f.coeff 0)))) (s.U j)) :
    Bill e v.base v.cHom g 0 (-10 * wild v.base N) (relative (s.run f)) := by
  have hb : Bill e v.base v.cHom g 0 (-discount v N (f.coeff 0)) (s.run (delta f)) := by
    refine s.bill_displacement hs v hc (le_max_left _ _)
      (fun a ha => (delta_based f hn a ha).le) (delta_zero f) ?_ hU
    intro i hi
    have hi' := (delta_based f hn i hi).ne'
    rw [delta_coeff f hi']
    exact hf i (by rwa [HahnSeries.mem_support, ← delta_coeff f hi']) hi'
  have hp := norm_pos_iff.mpr ((map_ne_zero v.cHom).mpr (inv_ne_zero h₀))
  have h := (bill_C (e := e) (h := g) (σ := v.cHom) (x := (f.coeff 0)⁻¹)
    (exp_log hp).ge).mul hb
  rw [add_zero] at h
  rw [relative, coeff_run_zero, delta_run]
  refine h.mono_b ?_
  have hl : 10 * wild v.base N + log ‖v.cHom (f.coeff 0)⁻¹‖ ≤ discount v N (f.coeff 0) :=
    le_max_right _ _
  linarith

end
end SectionConjecture.LogBound.PointEndpoint
