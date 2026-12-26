import SectionConjecture.LogBound.JointPlan.Centres.IntegralLifts
import SectionConjecture.LogBound.JointPlan.Centres.SelectedCentres

/-!
# Integral shifts on the nominated table

Trmark 7–31 and trperiod 1240–1260. Use a saturated cut containing
the required high rows on each side. Only the rows to be cleared by a
given column need agree, and the two sides may have different cuts.
The resulting integral coordinates work simultaneously at every lift.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open FlagInterpolation MarkedWires Restriction Restriction.Basis MeasuredFlags Filter

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
  (c a : WireSide W h d R b)

/-- A single projected kernel for solving the integer equations of a
column. The high-row restriction must remain saturated. -/
structure WireSide.Cut where
  marker : W.α → ℝ
  moving : c.basis.MovingCuts marker c.forgotten
  saturated : c.basis.SaturatedCuts marker

/-- Clearing the larger cut suffices for the actual marker. -/
def WireSide.Cut.Covers {s : WireSide W h d R b} (u : s.Cut) (μ : W.α → ℝ) : Prop :=
  ∀ (j : Request h d ⊕ Coeff h d R) i, movingWeight j < μ i → movingWeight j < u.marker i

namespace LiftPairing

variable {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
  [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E]
  (P : LiftPairing (S := S) E K) (v : ℕ → K →+* ℂ)
  (energy : ℝ) (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ)
  (T : ∀ i, P.Γ i → Option (LiftMatrices W I X O h d R))
  (D : ∀ i, P.Γ i → Reference h d → ℝ)

local notation "chosen" => P.pairedFrame c a v energy w u σ C n T D

/-- Recover both marker equalities on every successful lift. Neither
the Hodge record nor the moving weights have to be constant in the fibre. -/
theorem cuts_of_selected (mc : c.Cut) (ma : a.Cut) {i : ℕ}
    (hc : ∀ x z, T i x = some z →
      mc.Covers z.common.moving ∧ ma.Covers z.arc.moving) :
    c.basis.CommonCuts ((chosen).good i) ((chosen).mainFlags i) energy ∧
    a.basis.CommonCuts ((chosen).good i) ((chosen).arcFlags i) energy := by
  constructor
  · refine c.basis.commonCuts_of_le mc.moving mc.saturated ?_
    intro x hx
    obtain ⟨z, hz, _⟩ := (P.mem_pairedFrame_good c a v energy w u σ C n T D i x).mp hx
    refine ⟨z.H, z.data, z.common.moving, ?_, (hc x z hz).1⟩
    rw [(P.pairedFrame_at c a v energy w u σ C n T D hz).1]
    rfl
  · refine a.basis.commonCuts_of_le ma.moving ma.saturated ?_
    intro x hx
    obtain ⟨z, hz, _⟩ := (P.mem_pairedFrame_good c a v energy w u σ C n T D i x).mp hx
    refine ⟨z.H, z.data, z.arc.moving, ?_, (hc x z hz).2⟩
    rw [(P.pairedFrame_at c a v energy w u σ C n T D hz).2.1]
    rfl

/-- First take a certified cut on each side, then solve simultaneously
on the table. The resulting bounded shifts are independent of x. -/
theorem shifts_of_selected (torsion : ∀ i, (a.polynomial (w i)).c = 0)
    {l : Filter ℕ}
    (hc : ∀ᶠ i in l, ∃ (mc : c.Cut) (ma : a.Cut), ∀ x z, T i x = some z →
      mc.Covers z.common.moving ∧ ma.Covers z.arc.moving) :
    ∃ m m', let e := P.pairedPresentations c a energy v w u σ C n T D torsion m m'
      e.bounded l ∧ ∀ᶠ i in l, ∀ x ∈ (chosen).good i, e.LiftsAt i x := by
  have h := hc.mono fun i hi =>
    let ⟨mc, ma, hh⟩ := hi
    P.cuts_of_selected c a v energy w u σ C n T D mc ma hh
  exact (chosen).exists_presentations_of_saturated_cuts w c.basis a.basis
    (c.basis.integral I X O b.band c.polynomial w)
    (a.basis.integral I X O b.band a.polynomial w) rfl rfl torsion
    (c.kernelMarker energy) (a.kernelMarker energy) energy
    (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2)

end LiftPairing
end
end SectionConjecture.LogBound.JointPlan.Centres
