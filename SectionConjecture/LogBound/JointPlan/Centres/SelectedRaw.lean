import SectionConjecture.LogBound.JointPlan.Centres.SelectedBlocks

/-!
# The two original raw tables on a retained fibre

The simultaneous test takes total families of raw blocks. On an unused
index we can recycle one populated entry. This neither extends the
nomination nor asserts a flag identity at a missing entry.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.LiftPairing

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet Classical
open FlagInterpolation MarkedWires Restriction MeasuredFlags

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
  (c a : WireSide W h d R b) (B : Scales.Band) (energy : ℝ)
  {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
  [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  (P : LiftPairing (S := S) E K) (w u : ℕ → ℕ)
  (T : ∀ i, P.Γ i → Option (LiftMatrices W I X O h d R))
  (extra : ∀ i, P.Γ i → (z : LiftMatrices W I X O h d R) →
    z.Nomination c a B energy (w i) (u i) → Type*)

open ProbeProducts Filter

variable {H : Ranks.Hodge h d R}
  (pick : ∀ i x z, T i x = some z → P.SelectedCentres c a B energy w u T extra H i x z)

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
/-- There is a single extension of the two raw entries together.
It agrees on every populated lift with the chosen Hodge data and both
of its nominated probes, even if the lift is discarded later. -/
theorem selected_raw (populated : ∃ i x z, T i x = some z) :
    ∃ tab : ∀ i, P.Γ i → Σ z : LiftMatrices W I X O h d R,
      WireSide.RawBlocks z.common × WireSide.RawBlocks z.arc,
    ∀ i x z (hz : T i x = some z),
      let q := (pick i x z hz).nomination
      tab i x = ⟨z, q.common, q.arc⟩ := by
  obtain ⟨i₀, x₀, z₀, h₀⟩ := populated
  let q₀ := (pick i₀ x₀ z₀ h₀).nomination
  let Raw := Σ z : LiftMatrices W I X O h d R,
    WireSide.RawBlocks z.common × WireSide.RawBlocks z.arc
  let fallback : Raw := ⟨z₀, q₀.common, q₀.arc⟩
  let tab (i : ℕ) (x : P.Γ i) : Raw :=
    if h : ∃ z, T i x = some z then
      let q := (pick i x h.choose h.choose_spec).nomination
      ⟨h.choose, q.common, q.arc⟩
    else fallback
  refine ⟨tab, ?_⟩
  intro i x z hz
  have ht : ∃ z, T i x = some z := ⟨z, hz⟩
  have e : ht.choose = z := Option.some.inj (ht.choose_spec.symm.trans hz)
  unfold tab
  rw [dite_eq_left ht]
  subst z
  rfl

end
end SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
