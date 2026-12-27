import SectionConjecture.LogBound.PointEndpoint.Chart

/-!
# Bound the marked point on the chosen slots

Trperiod 981–1009 and Proof-OrdinaryRun §9.1. Choose the chart
growth bound before substitution. The same field and roots apply
throughout the open polydisk.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointEndpoint

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real
open PointRoots MovingGates LocalSplitting
open scoped Classical

namespace Chart

variable {I J K T : Type} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {φ : K →+* qbar} {N : ℕ}
    {s : Subst I J qbar} (D : Chart T φ s N) {v : Emb qbar}
    {e : J → ℕ+} {g : J → ℝ} {z : J → completedAt v.base}

/-- The local growth and input bounds. No value at the receiver is used. -/
structure Prices (v : Emb qbar) (e : J → ℕ+) (g : J → ℝ) : Prop where
  paid : ∀ t, ∃ C : ℝ, 0 ≤ C ∧
    (∀ i ∈ (D.f t).support, i ≠ 0 →
      v.abv ((D.f t).coeff i) ≤ exp (C * ∑ j, (i j : ℝ))) ∧
    ∀ j, Bill e v.base v.cHom g 0
      (-(displacementSlope I v C (discount v N ((D.f t).coeff 0)))) (s.U j)

variable {D}

theorem Prices.bill (h : D.Prices v e g) (t : T) :
    Bill e v.base (v.cHom.comp φ) g 0 (-10 * wild v.base N) (D.motion t) := by
  obtain ⟨_, hc, hf, hu⟩ := h.paid t
  exact bill_down φ v.cHom (D.inside t)
    (bill_relative s v D.moved (D.f t) (D.nonneg t) (D.initial t) hc hf hu)

/-- A marked sample of the actual moving endpoint over the field K. -/
def sample (h : D.Prices v e g) (hz : ∀ i, ‖z i‖ < rad e g i) :
    Sample T N (v.cHom.comp φ) z e g where
  P := D.P
  nonzero := D.nonzero
  f := D.motion
  based := D.based_motion
  bill := h.bill
  strict := hz

theorem value (h : D.Prices v e g) (hz : ∀ i, ‖z i‖ < rad e g i) (t : T) :
    (sample h hz).value t = eval v.cHom z (D.read t) := by
  rw [Sample.value_eq _ (fun i => D.P i ^ N) (fun _ => rfl), ← D.unfold_motion t,
    Puiseux.eval_up]
  rfl

end Chart

end
end SectionConjecture.LogBound.PointEndpoint
