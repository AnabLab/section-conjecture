import SectionConjecture.LogBound.JointPlan.Centres.SelectedCuts

/-!
# The same two integral shifts for all reference distances

Trmark 7–31 and trrank 293–360. Take the nominations already used
to read the two blocks, solve once for integral shifts, then realize
the geometric pairs on all good lifts with arbitrary distances.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.LiftPairing

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet Classical
open Filter FlagInterpolation MarkedWires Restriction MeasuredFlags

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
  (c a : WireSide W h d R b) (B : Scales.Band) (energy : ℝ)
  {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
  [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  (P : LiftPairing (S := S) E K) (w u : ℕ → ℕ)
  (T : ∀ i, P.Γ i → Option (LiftMatrices W I X O h d R))
  (extra : ∀ i, P.Γ i → (z : LiftMatrices W I X O h d R) →
    z.Nomination c a B energy (w i) (u i) → Type*)

variable {H : Ranks.Hodge h d R}
  (pick : ∀ i x z, T i x = some z → P.SelectedCentres c a B energy w u T extra H i x z)

variable [IsAlgClosed K] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E]
  (v : ℕ → K →+* ℂ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ)
  (ha : ∀ i, (a.polynomial (w i)).c = 0)

include pick in
/-- Choose the shifts before the readings. On every good lift use
the given locations and extensions on the selected Hodge record. -/
theorem selected_pairs {l : Filter ℕ}
    (cuts : ∀ᶠ i in l, ∃ (mc : c.Cut) (ma : a.Cut), ∀ x z, T i x = some z →
      mc.Covers z.common.moving ∧ ma.Covers z.arc.moving) :
    ∃ m m', ∀ D : ∀ i, P.Γ i → Reference h d → ℝ,
      let F := P.pairedFrame c a v energy w u σ C n T D
      let e := P.pairedPresentations c a energy v w u σ C n T D ha m m'
      e.bounded l ∧ ∀ᶠ i in l, ∀ x ∈ F.good i, Nonempty (PairAt e B u H i x) := by
  obtain ⟨m, m', hb, hl⟩ :=
    P.shifts_of_selected c a v energy w u σ C n T (fun _ _ _ => 0) ha cuts
  refine ⟨m, m', fun D => ⟨hb, ?_⟩⟩
  filter_upwards [hl] with i hi x hx
  obtain ⟨z, hz, hv, valid⟩ := (P.mem_pairedFrame_good c a v energy w u σ C n T D i x).mp hx
  exact ⟨(pick i x z hz).pair v σ C n D ha m m' hv valid (hi x hx)⟩

end
end SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
