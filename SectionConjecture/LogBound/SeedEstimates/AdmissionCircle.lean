import SectionConjecture.LogBound.SeedEstimates.IssuedReading
import SectionConjecture.LogBound.ScalarCopy.Internal

/-!
# Admission of the fixed moving program

Trmark 298–318 and trcal 114–189. The two charts are part of the issued
instruction. Only their measured values on the tested circle matter.
The shifted representative at zero fixes the target for the same disk.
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
open ScalarCopy.Labels MarkedSystems FormalFlags
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation hiding ht Maps

universe u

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

set_option maxHeartbeats 400000 in
/-- The measured circle of the specified program suffices to admit it.
The disk may depend on the observation. It is common to all markings. -/
theorem admit_issued (hε : 0 < ε) (hκ : 0 < κ) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype (columns D).E] [DecidableEq (columns D).E]
      (i : ★ℕ) {c : ℕ} {β : ★ℝ}
      (o : OrientationData ☆((w i ^ 2 : ℕ) : ℝ) β ☆(A i) c)
      (width : rig.width = diskCap.width)
      {p : ★ℝ → Prop} [Alcove p] (F : AnalyticFrame p (columns D).E)
      (G : GL (columns D).E (★ℚ_[2])) {P : ℕ} (X : Case (columns D).E),
      let k := ☆((w i ^ 2 : ℕ) : ℝ)
      let S := ☆((ℓ i).S true)
      let b₀ : ★CentralBand := ☆b
      let j := ☆(w i)
      let B₀ : Band := ☆(b₀.band j)
      let smp : ★(N i) → Samples ☆(A i) (CircleSeed.after (☆b) ☆(w i) (☆D)) :=
        fun ν => ☆(direct (R := fun _ => R) r pages b w D W g i (φ i) ν)
      OrientationData.ComesFromEngine ☆(A i) → 1 ≤ c → X.Costs k P →
      Wide k (OrientationData.margin P) B₀ → BoundLE Limited p → Holds p k →
      Both p X.rack → X.F = F.F 0 → Both Limited G →
      Huge S → S ≤ k → BoundLE p (Subpower (sExp S)) → ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) →
      ∀ m : (B₀.line (columns D).E).Register ☆(A i), o.Rep m (untwist G (o.meter.run B₀ X)) →
      (☆(Pt i) : (CircleSeed.after (☆b) ☆(w i) (☆D)).Register ☆(A i)) = m.shift (diskCap.lo - rig.lo) →
      (∀ z, cnorm z = sExp (-S) → ∀ ν (θ : ★ℝ), ☆(θ ∈ Set.range (rootAngle (ℓ i))) →
        (o.toRegisterModel.recast diskCap width).Rep ((smp ν).at z θ)
          (untwist G (o.meter.run B₀ {X with F := F.F z}))) →
      test (admitsUsing r pages b w D W g ℓ C' ε κ Pt φ) i := by
  eventually M =>
  intro _ _ _ _ i c β o width p _ F G P X k S b₀ j B₀ smp warm hc costs wide
    low scale rack origin bg large le hp deep m rep target circle
  have cap : diskCap.width = ☆(GridInputs.cap.width) := by
    rw [‡diskCap_width_eq]
    transfer
    exact GridInputs.width.symm
  have positive : 0 < st (☆(ε / 32) : ★ℝ) := by
    apply (‡(SafeBill.fixed (ε / 32) (by positivity))).st_pos
    transfer
    positivity
  obtain ⟨y, hy, pin⟩ := ‡marked_spec o width F G smp (S := S) (C' := ☆(C' i))
    ☆(Set.range (rootAngle (ℓ i))) warm hc costs wide low scale rack origin bg
    large le hp deep cap positive
    (fun z hz ν θ hθ => ⟨_, circle z hz ν θ (by transfer +merge [hθ]; exact hθ), Near.refl _⟩)
  refine ‡(test_using r pages b w D W g ℓ C' ε κ Pt φ) i y hy ?_
  have hpos : 0 < st (☆κ : ★ℝ) := by
    apply (‡(SafeBill.fixed κ hκ.le)).st_pos
    transfer
    exact hκ.ne'
  rw [target]
  refine (pin m rep _ hpos).trans ?_
  unfold sSqrt sLog
  transfer +merge
  exact le_rfl

end SectionConjecture.LogBound.SeedEstimates.M5
