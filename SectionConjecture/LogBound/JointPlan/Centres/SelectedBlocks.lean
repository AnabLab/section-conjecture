import SectionConjecture.LogBound.JointPlan.Centres.SelectedCentres
import SectionConjecture.LogBound.JointPlan.Centres.LongBlocks

/-!
# Reading the two long probes off the selected nomination

Trmark 7–63, trrank 45–98 and 293–360. The centre and reset witnesses
refer to the exact direct sums retained by the lift table. Read those
same direct sums across the fibre before choosing any markings.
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

local notation "Blocks" => LongBlocks (systems W h d R I X O)

/-- Read both long probes with the exact same Hodge data, even when the
markings on a lift will be varied later. The unused branch is irrelevant
on the full-fibre event. -/
def selectedBlocks (i : ℕ) (x : P.Γ i) : Blocks × Blocks :=
  if ht : ∃ z, T i x = some z then
    let z := ht.choose
    let s := pick i x z ht.choose_spec
    (LongBlocks.ofRaw z.data energy s.nomination.common,
      LongBlocks.ofRaw z.data energy s.nomination.arc)
  else
    let empty : Blocks := ⟨⊥, ⊥, 0, ⊥, ⊥, 0⟩
    (empty, empty)

local notation "blocks" => P.selectedBlocks c a B energy w u T extra pick

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
/-- Recover the original blocks together with the nomination whose
`witness` stores the conditions on the issue-time table. -/
theorem selectedBlocks_at {i : ℕ} {x : P.Γ i} {z : LiftMatrices W I X O h d R}
    (hz : T i x = some z) :
    let s := pick i x z hz
    blocks i x = (LongBlocks.ofRaw z.data energy s.nomination.common,
      LongBlocks.ofRaw z.data energy s.nomination.arc) := by
  have ht : ∃ z, T i x = some z := ⟨z, hz⟩
  rw [selectedBlocks, dite_eq_left ht]
  have he : z = ht.choose := Option.some.inj (hz.symm.trans ht.choose_spec)
  subst z
  rfl

variable [IsAlgClosed K] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E]
  (v : ℕ → K →+* ℂ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ)
  (D : ∀ i, P.Γ i → Reference h d → ℝ)

local notation "paired" => P.pairedFrame c a v energy w u σ C n T D

/-- The two hypotheses on long blocks of the joint comparison hold
pointwise at every retained lift, for any reference distances. -/
theorem selectedBlocks_reads (i : ℕ) (x : P.Γ i) (hx : x ∈ (paired).good i) :
    (blocks i x).1.Reads ((paired).mainFlags i x) ∧
    (blocks i x).2.Reads ((paired).arcFlags i x) := by
  obtain ⟨z, hz, _⟩ := (P.mem_pairedFrame_good c a v energy w u σ C n T D i x).mp hx
  have atLift := P.pairedFrame_at c a v energy w u σ C n T D hz
  rw [selectedBlocks_at c a B energy P w u T extra pick hz, atLift.1, atLift.2.1]
  exact ⟨LongBlocks.reads_ofRaw z.data energy (pick i x z hz).nomination.common c (w i),
    LongBlocks.reads_ofRaw z.data energy (pick i x z hz).nomination.arc a (w i)⟩

end
end SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
