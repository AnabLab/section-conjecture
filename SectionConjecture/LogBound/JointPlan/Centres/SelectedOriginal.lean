import SectionConjecture.LogBound.JointPlan.Centres.OriginalOrdinal
import SectionConjecture.LogBound.JointPlan.Centres.SelectedBlocks

/-!
# The two original products of the picked nomination

Trmark 7–31 and 188–220. On a day when the original table is
populated on the whole fibre, including at unsuccessful lifts, take
the very bases already picked by the centre calculation. No extension
of this table to a system of bases on other days is needed.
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

open Active Active.Stage Realization ActiveRegister TorusCharts.LevelMarkings

attribute [local instance] Arena.Facts.holds StateSpace.CoreLaw.holds Frame.finite
  MarkedWires.Family.first MarkedWires.Family.second
  SpreadFrames.ring SpreadFrames.algebra

local notation "blocks" => P.selectedBlocks c a B energy w u T extra pick

variable [IsAlgClosed K] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E]
  (v : ℕ → K →+* ℂ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ)
  (D : ∀ i, P.Γ i → Reference h d → ℝ)

local notation "paired" => P.pairedFrame c a v energy w u σ C n T D


/-- The flag equalities only need a populated entry. Neither the
nomination nor the probes change on the discarded part of the fibre. -/
theorem populated_reads {i : ℕ} {x : P.Γ i} {z : LiftMatrices W I X O h d R}
    (hz : T i x = some z) :
    (blocks i x).1.Reads ((paired).mainFlags i x) ∧
    (blocks i x).2.Reads ((paired).arcFlags i x) := by
  have atLift := P.pairedFrame_at c a v energy w u σ C n T D hz
  rw [selectedBlocks_at c a B energy P w u T extra pick hz, atLift.1, atLift.2.1]
  exact ⟨LongBlocks.reads_ofRaw z.data energy (pick i x z hz).nomination.common c (w i),
    LongBlocks.reads_ofRaw z.data energy (pick i x z hz).nomination.arc a (w i)⟩

/-- On good lifts these same blocks and flags meet the hypotheses
of `FullLift.central` for the two measured cases. -/
theorem selected_bounded (i : ℕ) (x : P.Γ i) (hx : x ∈ (paired).good i)
    (hk : 2 ≤ u i) (hs : 1 / 2 ≤ σ i) :
    FullLift.bounded b.radius (blocks i x).1 ((paired).mainFlags i x) ∧
    FullLift.bounded b.radius (blocks i x).2 ((paired).arcFlags i x) := by
  have hr := P.selectedBlocks_reads c a B energy w u T extra pick v σ C n D i x hx
  obtain ⟨z, hz, _, hv⟩ := (P.mem_pairedFrame_good c a v energy w u σ C n T D i x).mp hx
  obtain ⟨h₁, h₂, _⟩ := P.pairedFrame_at c a v energy w u σ C n T D hz
  obtain ⟨hm, hf, hg, _⟩ := (c.estimated z.data energy (w i) z.common hv.common).bounds hk hs
  obtain ⟨hm', hf', hg', _⟩ := (a.estimated z.data energy (w i) z.arc hv.arc).bounds hk hs
  refine ⟨⟨hr.1, ?_⟩, ⟨hr.2, ?_⟩⟩
  · rw [h₁]
    exact ⟨hf, hg, hm⟩
  · rw [h₂]
    exact ⟨hf', hg', hm'⟩

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch} {N : ℕ}
    {vr : Grid.Rates} (G : GridInputs.Layer Q N vr) (p : ℕ) (width ε : ℝ)
    {U : Type} [CommRing U] [IsDomain U] [Algebra U E]
    {A : Type} [Fintype A] {k : ℝ}
    (Λ : SpreadFrames U h d A) (delay : ℕ → ℕ) (hk : 1 < k) (i : ℕ)
    (ν : Request h d) (alt : A)

local notation "here" => b.band (sch.scale i)
local notation "Z" => systems W h d R I X O

/-- Read the charts out of the witness for the picked bases. Each
interpretation on a lift is fixed before choosing the ordinal. -/
theorem selected_original
    (mc : ∀ (x : P.Γ i) (z : LiftMatrices W I X O h d R)
      (q : z.Nomination c a B energy (w i) (u i)), extra i x z q →
      MarkedFibre (c.basis.ingress here I X O (c.polynomial (sch.scale i)))
        (Frames (Λ.F ν alt) (((v i).comp x.toRingHom).comp (algebraMap U E))))
    (ma : ∀ (x : P.Γ i) (z : LiftMatrices W I X O h d R)
      (q : z.Nomination c a B energy (w i) (u i)), extra i x z q →
      MarkedFibre (a.basis.ingress here I X O (a.polynomial (sch.scale i)))
        (Frames (Λ.F ν alt) (((v i).comp (P.pair i x).toRingHom).comp (algebraMap U E))))
    (full : ∀ x, ∃ z, T i x = some z)
    (slot : P.Γ i × Fin (Λ.count P delay hk i ν alt)) :
    let x := slot.1
    let z := (full x).choose
    let q := pick i x z (full x).choose_spec
    let l := pullback (Λ.F ν alt) ((v i).comp x.toRingHom)
      (Λ.send P delay hk i ν alt x.toRingHom (v i) slot.2)
    let r := pullback (Λ.F ν alt) ((v i).comp (P.pair i x).toRingHom)
      (Λ.send P delay hk i ν alt (P.pair i x).toRingHom (v i) slot.2)
    let s := ((Z).shape.format width).levels ε
    FullLift.Original G (paired).common s p u σ i ((paired).mainFlags i x) (blocks i x).1
      (mc x z q.nomination q.witness) l
      ((paired).splitCommon G p u σ width ε (fun j y => (blocks j y).1) i x) ∧
    FullLift.Original G (paired).arc s p u σ i ((paired).arcFlags i x) (blocks i x).2
      (ma x z q.nomination q.witness) r
      ((paired).splitArc G p u σ width ε (fun j y => (blocks j y).2) i x) := by
  intro x z q l r s
  obtain ⟨hl, hr⟩ := P.populated_reads c a B energy w u T extra pick v σ C n D
    (full x).choose_spec
  exact ⟨FullLift.original_of_split G (paired).common s p u σ i _ _
      (mc x z q.nomination q.witness) l rfl hl,
    FullLift.original_of_split G (paired).arc s p u σ i _ _
      (ma x z q.nomination q.witness) r rfl hr⟩

end
end SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
