import SectionConjecture.LogBound.SeedEstimates.IssuedCharts
import SectionConjecture.LogBound.SeedEstimates.IssuedAdmission
import SectionConjecture.LogBound.SeedEstimates.IssuedSpec

/-!
# Use the two issued charts throughout the measured circle

Test A of the experiment, trwindow 92–116 and trcal 114–189. The source and
the two gradings are specified before the observation. The maps on a
particular circle can be checked in the coordinates of that observation.
Only the disk is chosen at the stage.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard Wire Wire.Register HodgeState ArchSlice Transport.PeriodCalibration Active.Stage
open Availability Matrix PadCalculus ValuedLattice
open scoped Grid Alphabet

universe u

section Admission

variable {B : Type} {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type} {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : ℕ → Λ → PairedData}
    (pages : ∀ i l, BlockPage n R (sh l) (data i l))
    (b : CentralBand) (w : ℕ → ℕ) (D : FI)
    {A : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A i) GridInputs.cap Unit)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R b K.len → ℂ → ℝ → Smooth (n b))
    (ℓ : ℕ → PrescribedBranch ℂ) (C' : ℕ → ℝ) (ε κ : ℝ)
    (Pt : ∀ i, A i (Band.regionWire (b.band (w i)) D).X)
    (φ : ∀ i, DigitWindows.Pattern (r.stdWire (b.preimage (w i)) (data i)).X
      (Band.regionWire (b.preimage (w i)) D).X)

/-- A single disk for the issued pattern, simultaneous over the markings. -/
def admitsUsing : Set ℕ :=
  {i | ∃ y, AdmitsUsing r (pages i) b (w i) D (W i) (g i) (ℓ i) (C' i) ε κ (Pt i) (φ i) y}

/-- Descending a specializing disk of the issued sample retains its pattern. -/
theorem test_using :
    ∀ᵂ M, ∀ (i : ★ℕ) (y : Wire.Field ☆(A i) (CircleSeed.after (☆b) ☆(w i) (☆D))),
      (∀ ν : ★(N i), IsSpec (a := ☆(A i)) (A := CircleSeed.after (☆b) ☆(w i) (☆D))
        ☆(GridInputs.cap.width) ☆((w i ^ 2 : ℕ) : ℝ)
        ☆((ℓ i).S true) ☆(C' i) ☆(ε / 32)
        (show Samples ☆(A i) (CircleSeed.after (☆b) ☆(w i) (☆D)) from
          ☆(direct (R := fun _ => R) r pages b w D W g i (φ i) ν))
        y ☆(Set.range (rootAngle (ℓ i)))) →
      rd (y 0) ☆(Pt i) ≤ ☆(κ * √(Real.log (w i ^ 2 : ℕ))) →
      test (admitsUsing r pages b w D W g ℓ C' ε κ Pt φ) i := by
  eventually M =>
  intro i y hs hc
  unfold IsSpec at hs
  unfold test
  transfer +merge [hs, hc]
  exact ⟨y, hs, hc⟩

end Admission

variable {B : Type} {n : B → Type} {R : B → ℕ → Type}
    {J : Type} [Finite J] {W₀ : J → Type} [∀ j, Finite (W₀ j)]

/-- The issued charts on a specified wire at a stage. -/
def IssuedCharts.AtStage [M : World] {U B₀ C : Wire} (q : Hom U C) (i : Hom B₀ C)
    (p : Grid.Pattern U B₀) : Prop := ☆(IssuedCharts.Presents U B₀ C q i p)

/-- On the actual ordered input, first read the subquotient using the two
commuting squares, then restore the digits. This gives the circle premise
of `issued_spec` with the original pattern, including its cyclic sections. -/
theorem measured_using :
    ∀ᵂ M, ∀ [BandRules M] {k β : ★ℝ} {a : ★ Arena} {t : Temp}
      {r₀ : RegisterModel (sLog k) a t} {m : ℕ} {N₀ : ℕ → ℕ}
      (d : Measure k β m N₀ r₀.toValuedLattice)
      {U : Wire} {K : ★(J → Region)}
      (v : ★(∀ j, SamplePages.Block n R (W₀ j) (K j)))
      (e : ★((∀ j, panel (W₀ j) (K j)) ≃+ U.X)) (T : ★ℝ) (b₀ : ★ CentralBand)
      (w₀ : ★ℕ) {I : Type} [DecidableEq I] [Fintype I] [FrameIx I]
      (p : Grid.Pattern U (CircleSeed.before b₀ w₀ (ixOf I))) (song : ★(BlockStates n R a))
      {X : Case I} (G : GL I (★ℚ_[2])),
      let B₀ := CircleSeed.before b₀ w₀ (ixOf I)
      let x := inputs v e T song
      Valid k ☆(b₀.band w₀) → X.Good k → Limited (level (sLog k) ☆(-b₀.move (w₀ ^ 2))) →
      ∀ {C U' B' : Wire} (q : Hom U C) (i : Hom B₀ C),
        IssuedCharts.AtStage q i p →
        ∀ (δ : DropSpec U' B') (s : Hom U U') (u : Hom B₀ B') (h : Hom C δ.via),
          h.Inj → h.comp q = δ.q.comp s → h.comp i = δ.i.comp u →
          Live (sLog k) t x →
          pull u (residue δ (push s (r₀.obj x))) =
            untwist G (d.run ☆(b₀.preimage w₀) X) →
          r₀.Rep (displayed v e T b₀ w₀ (ixOf I) p song)
            (untwist G (d.run ☆(b₀.band w₀) (X.shift ☆(-b₀.move (w₀ ^ 2))))) := by
  eventually M =>
  intro _ k β a t r₀ m N₀ d U K v e T b₀ w₀ I _ _ _ p song X G B₀ x valid good low
    C U' B' q i hp δ s u h inj left right live read
  refine ‡(moving_measure (I := n) (R := R) (W := W₀)) (r := r₀)
    d v e T b₀ w₀ p song G valid good low ?_
  rw [← read]
  exact ‡IssuedCharts.observed q i p hp δ s u h inj left right (r₀.rep_obj live)

end SectionConjecture.LogBound.SeedEstimates.M5
