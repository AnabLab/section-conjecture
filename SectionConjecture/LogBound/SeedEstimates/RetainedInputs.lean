import SectionConjecture.LogBound.SeedEstimates.BothInputs

/-!
# Read the two probes using only the witnesses retained by the cuts

In trmark 7–31 and 188–220 the original observations are fixed before
testing the good lifts. The selection in `centres_of_cuts` records the
nomination only on a large set. We keep the full physical table there,
including the same witness for both readings and any further conditions.
-/


set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid ValuedLattice
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows Matrix
open MarkedSystems FormalFlags FlagInterpolation MarkedWires
open SectionConjecture.LogBound.JointPlan.Centres
open SectionConjecture.LogBound.JointPlan.ProbeProducts
open Restriction MeasuredFlags WireSide
open scoped Alphabet

variable {R P ι : Type} [CommRing R] [Tangent.Current] [Finite ι]
    {D : Bare R P ι} {d : Plan D.φ D.root.n D.root.shot D.root.flag}
    {win : D.Window d} {I X O : FI} {h t r : ℕ}
variable {b : CentralBand} {c a : WireSide D.root.n h t r b}
    {B : Scales.Band} {energy : ℝ} {w u : ℕ → ℕ} {σ : ℕ → ℝ} {C : ℝ} {n : ℕ}
    {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (L : LiftPairing (S := S) E K) {v : ℕ → K →+* ℂ} {H : Ranks.Hodge h t r}
    {T : ∀ i, L.Γ i → Option (LiftMatrices D.root.n I X O h t r)}
    [IsAlgClosed K] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E]
    {D₀ : ∀ i, L.Γ i → Reference h t → ℝ}

local notation "paired" => L.pairedFrame c a v energy w u σ C n T D₀

attribute [local instance] LiftPairing.fibreNonempty

/-- Use the table supplied by the physical selection on any nonempty
retained set. Only the totalization of the raw probes uses a fallback.
Both bounds refer to the original displays, including their measured flags. -/
theorem retained_inputs (hs : win.Specializes) (wt : D.root.n.α → ℤ)
    (pb pa : ∀ i, L.Γ i → P) (retained : Set ℕ) (ne : retained.Nonempty)
    (large : ∀ i ∈ retained, 2 ≤ u i ∧ 1 / 2 ≤ σ i)
    {C₀ : ℝ} {n₀ : ℕ}
    (keep : ∀ i, L.Γ i → LiftPairing.BlockInput c a B energy v w u σ C₀ n₀ H I X O i → Prop)
    (given : ∀ i ∈ retained, ∀ x, ∃ z, T i x = some z ∧ z.H = H ∧
      ∃ s q, keep i x s ∧ s.Matches z q)
    (land : ∀ i ∈ retained, ∀ x s, keep i x s →
      AtBoth win win (pb i x) (pa i x) s ∧
      (∀ j, s.μ j = (wt j : ℝ) / 2) ∧ (∀ j, s.ν j = (wt j : ℝ) / 2)) :
    ∃ tab : ∀ i, L.Γ i → Σ z : LiftMatrices D.root.n I X O h t r,
      RawBlocks z.common × RawBlocks z.arc,
      (∀ i ∈ retained, ∀ x, ∃ z, T i x = some z ∧ z.H = H ∧
        ∃ s q, keep i x s ∧ s.Matches z q ∧ tab i x = ⟨z, q.common, q.arc⟩) ∧
      ∀ i ∈ retained, ∀ x ∈ (paired).good i,
        let q := tab i x
        win.Lands (pb i x) q.2.1.activeMoving q.2.1.dormantMoving ∧
        win.Lands (pa i x) q.2.2.activeMoving q.2.2.dormantMoving ∧
        (∀ j, q.1.common.moving j = (wt j : ℝ) / 2) ∧
        (∀ j, q.1.arc.moving j = (wt j : ℝ) / 2) ∧
        FullLift.bounded b.radius (LongBlocks.ofRaw q.1.data energy q.2.1)
          ((paired).mainFlags i x) ∧
        FullLift.bounded b.radius (LongBlocks.ofRaw q.1.data energy q.2.2)
          ((paired).arcFlags i x) := by
  classical
  let T' := fun i (x : L.Γ i) => if i ∈ retained then T i x else none
  have eq (i) (hi : i ∈ retained) (x) : T' i x = T i x := by simp [T', hi]
  let extra := fun i (x : L.Γ i) (z : LiftMatrices D.root.n I X O h t r)
      (q : z.Nomination c a B energy (w i) (u i)) =>
    {s : LiftPairing.BlockInput c a B energy v w u σ C₀ n₀ H I X O i //
      keep i x s ∧ s.Matches z q}
  have pick : ∀ i x z, T' i x = some z →
      Nonempty (L.SelectedCentres c a B energy w u T' extra H i x z) := by
    intro i x z hz
    have hi : i ∈ retained := by
      by_contra no
      simp [T', no] at hz
    obtain ⟨z', hz', hH, s, q, hk, hm⟩ := given i hi x
    have e := Option.some.inj (hz.symm.trans ((eq i hi x).trans hz'))
    subst z'
    exact ⟨⟨hz, hH, q, s, hk, hm⟩⟩
  let choose := fun i x z hz => Classical.choice (pick i x z hz)
  have pop : ∃ i x z, T' i x = some z := by
    obtain ⟨i, hi⟩ := ne
    let x : L.Γ i := Classical.arbitrary _
    obtain ⟨z, h, _⟩ := given i hi x
    exact ⟨i, x, z, (eq i hi x).trans h⟩
  obtain ⟨tab, read, both⟩ := paired_inputs L choose hs wt pb pa retained pop large
    (C := C) (n := n) (D₀ := D₀) (C₀ := C₀) (n₀ := n₀) (by
      intro i hi x _ z hz
      let w₀ := (choose i x z hz).witness
      exact ⟨w₀.val, w₀.property.2, land i hi x w₀.val w₀.property.1⟩)
  refine ⟨tab, ?_, ?_⟩
  · intro i hi x
    obtain ⟨z, hz, hH, _⟩ := given i hi x
    have hz' := (eq i hi x).trans hz
    let sel := choose i x z hz'
    exact ⟨z, hz, hH, sel.witness.val, sel.nomination, sel.witness.property.1,
      sel.witness.property.2, read i x z hz'⟩
  · intro i hi x hx
    obtain ⟨z, hz, valid⟩ := (L.mem_pairedFrame_good c a v energy w u σ C n T D₀ i x).mp hx
    have hz' := (eq i hi x).trans hz
    have rows := both i hi x
      ((L.mem_pairedFrame_good c a v energy w u σ C n T' D₀ i x).mpr ⟨z, hz', valid⟩)
    obtain ⟨mf, af, _⟩ := L.pairedFrame_at c a v energy w u σ C n T D₀ hz
    obtain ⟨mf', af', _⟩ := L.pairedFrame_at c a v energy w u σ C n T' D₀ hz'
    simp only [mf', af'] at rows
    simpa only [mf, af] using rows

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window
