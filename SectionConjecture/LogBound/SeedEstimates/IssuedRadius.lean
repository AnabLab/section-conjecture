import SectionConjecture.LogBound.SeedEstimates.PaidHorizontal
import SectionConjecture.LogBound.FullRows.Extend

/-!
# The issued radius at the prescribed embedding

Trmark 397–425. The slope sent to a number field is an infimum over
places of its algebraic closure. A particular extension need not
attain this infimum. Descend the coefficients of the actual sheets,
then read that same estimate back at the prescribed embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts.LevelFactors PointEndpoint LocalSplitting Real
open scoped Grid Alphabet

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (p : Wire b ℓ σ) {K : Type} [Field K] [NumberField K] (ψ : K →+* qbar)
    (cover : ↑p.routeTest ⊆ Set.range ψ) (inputs : p.InputsOver ψ)
    (D : ℕ) (v : Emb qbar)

/-- The issued slope, pulled back to a particular extension. -/
def issuedSlope : p.A → ℝ :=
  (p.wireBudget ψ D).h v.base (v.cHom.comp ψ)

include cover inputs

/-- Every element on the substituted vertex sheet has a price with
the issued slope. Its additive offset and pole allowance can depend
on the element. -/
theorem issued_mark (i : Fin (p.r.n + 1)) (a : p.M.F.A) :
    ∃ (m : ℕ) (c : ℝ), Bill p.e v.base v.cHom (p.issuedSlope ψ D v)
      (pin p.e (p.s.ι none) m) c (p.marks i a) := by
  have hv := (Route.field_test p.M p.U p.r).choose_spec ψ cover p.γ i a
  have mem : p.marks i a ∈ Set.range (up ψ) := run_mem ψ p.s _ hv inputs
  have ok : OnM ψ (box (p.marks i a)) := Matrix.ext fun _ _ => up_down _ mem
  have light : Lights p.v p.e (p.s.ι none) p.marks := p.lit.subst p.fits
  obtain ⟨t, ht, bills⟩ := (light i).2
  obtain ⟨m, o, ho⟩ := bills a
  obtain ⟨B, _, _, cap⟩ := o.envelope
  refine ⟨0 + m, B v.base, ?_⟩
  have Q : Quote p.e v.base (v.cHom.comp ψ) (p.issuedSlope ψ D v)
      (pin p.e (p.s.ι none) (0 + m)) (B v.base) (downM ψ (box (p.marks i a))) := by
    refine press_quote_zero ψ (p.zeroSlots v.base) p.v.s ok ?_
    intro x hx
    have hh : p.v.h x ≤ zeroOn (p.zeroSlots v.base) (p.v.s x) := by
      rw [← hx]
      intro j
      by_cases hj : j ∈ p.zeroSlots x.base
      · simp [p.zeroSlots_spec x j hj, zeroOn, hj]
      · rw [zeroOn_of_not_mem hj]
        exact p.v.hs x j
    have hb := ho x 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ht.center, Nat.cast_zero, mul_zero,
      add_zero] at hb
    exact hb.quote.mono hh (zeroOn_nonneg (p.v.s.nonneg x)) le_rfl
      ((cap x).trans (by rw [hx]))
  have H := FullRows.quote_map_up ψ v.cHom Q
  rw [ok] at H
  exact H

/-- Recover the normalized displacement over the algebraic closure at
this same slope. -/
theorem issued_motion {R I : Type} [CommRing R] (φ : R →+* p.S.A) (u : I → Rˣ)
    {N : ℕ} (paid : PaidUnits p.U p.M N (fun i => Units.map φ.toMonoidHom (u i)) p.w) (i : I) :
    Bill p.e v.base v.cHom (p.issuedSlope ψ D v) 0 0 (relative (p.unitRead φ u i)) := by
  have H := p.motion_bill φ u paid ψ cover inputs D v.base (v.cHom.comp ψ) i
  rw [← p.motion_up φ u ψ cover inputs i]
  exact FullRows.quote_map_up ψ v.cHom
    (H.mono_b (show -10 * wild v.base N ≤ 0 by have := wild_nonneg v.base N; linarith)).quote

omit cover inputs

/-- The point may have zero entries, except in the pole position. -/
private theorem absolute_pin {J : Type} [Fintype J] [DecidableEq J]
    {e : J → ℕ+} {h : J → ℝ} {j₀ : J} {m : ℕ} {c : ℝ} {f : Puiseux J qbar}
    {z : J → completedAt v.base} (H : Bill e v.base v.cHom h (pin e j₀ m) c f)
    (hz : ∀ j, ‖z j‖ < rad e h j) (hn : z j₀ ≠ 0) : Absolute v.cHom z f := by
  obtain ⟨r, hr, hz'⟩ := ArcGates.exists_rad_of_lt e hz
  let s := Function.update r j₀ (-(((e j₀ : ℕ) : ℝ) * log ‖z j₀‖))
  have he : 0 < ((e j₀ : ℕ) : ℝ) := by positivity
  have hp := norm_pos_iff.mpr hn
  have hs : ∀ j, h j < s j := by
    intro j
    by_cases hj : j = j₀
    · subst j
      rw [show s j₀ = _ from Function.update_self ..]
      have h' := hz j₀
      rw [rad, ← log_lt_log_iff hp (exp_pos _), log_exp] at h'
      have hlt : h j₀ / ((e j₀ : ℕ) : ℝ) < -log ‖z j₀‖ := by linarith
      rw [div_lt_iff₀ he] at hlt
      linarith
    · simpa [s, hj] using hr j
  have eq : ‖z j₀‖ = rad e s j₀ := by
    simp only [rad, s, Function.update_self]
    rw [neg_div, neg_neg, mul_div_cancel_left₀ _ he.ne', exp_log hp]
  have hi : Inside e (pin e j₀ m) s z := by
    constructor
    · intro j
      by_cases hj : j = j₀
      · subst j; exact eq.le
      · simpa [rad, s, hj] using hz' j
    · intro j hj
      by_cases h : j = j₀
      · subst j; exact eq
      · simp [pin, h] at hj
  exact H.quote.bulk.guard.absolute H.quote.pole hi hs () ()

include cover inputs in
theorem issued_absolute {z : p.A → completedAt v.base}
    (hz : ∀ j, ‖z j‖ < rad p.e (p.issuedSlope ψ D v) j)
    (hn : z (p.s.ι none) ≠ 0) (i : Fin (p.r.n + 1)) (a : p.M.F.A) :
    Absolute v.cHom z (p.marks i a) := by
  obtain ⟨_, _, h⟩ := p.issued_mark ψ cover inputs D v i a
  exact absolute_pin v h hz hn

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
