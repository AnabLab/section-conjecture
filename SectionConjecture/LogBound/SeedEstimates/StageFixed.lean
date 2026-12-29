import SectionConjecture.LogBound.SeedEstimates.AdmissionCircle
import SectionConjecture.LogBound.SeedEstimates.SpinPage

/-!
# The fixed moving program at the original probe

Trcal 114–189. A single pair of circles supplies every position and
root angle required by the test. Keep the two issued charts throughout
the measurement and compare the centre with the given shifted probe.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard Wire Wire.Register HodgeState ArchSlice Transport.PeriodCalibration Active
open Active.Stage
open scoped Grid Alphabet

open Availability Matrix PadCalculus ValuedLattice ScalarCopy.Labels
open JointPlan.ProbeProducts JointPlan.Centres
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation hiding ht Maps
open MarkedSystems FormalFlags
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
/-- Admit precisely the pattern selected at issue, with the displayed centre. -/
theorem stage_fixed (P : ℕ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype (columns D).E] [DecidableEq (columns D).E]
      (i : ★ℕ) {c : ℕ} {β : ★ℝ}
      (m : GridSystem ☆((w i ^ 2 : ℕ) : ℝ) ☆(A i) c) (hβ : m.Generic β)
      (width : rig.width = diskCap.width)
      {p : ★ℝ → Prop} [Alcove p] (F : AnalyticFrame p (columns D).E)
      (G : Tape (★ℂ) (columns D).E) (H : GL (columns D).E (★ℝ))
      (T : GL (columns D).E (★ℤ_[2])) (μ : (columns D).E → ℝ)
      (E Y : Case (columns D).E) (F₀ G₀ : iFlt ℂ (columns D).E) (ω : iVec ℝ (columns D).E)
      (sheet : Sheet ☆(A i)) {Q : ℕ},
      let b₀ : ★CentralBand := ☆b
      let j := ☆(w i)
      let B₀ : Band := ☆(b₀.band j)
      let k := ☆((w i ^ 2 : ℕ) : ℝ)
      let S := ☆((ℓ i).S true)
      let X : Case (columns D).E := ⟨F.F 0, G, H⟩
      let smp : ★(N i) → Samples ☆(A i) (CircleSeed.after (☆b) ☆(w i) (☆D)) :=
        fun ν => ☆(direct (R := fun _ => R) r pages b w D W g i (φ i) ν)
      ∀ a : Relabel (B₀.line (columns D).E) (B₀.line (columns D).E),
      a.Mirrors (B₀.pMap T⁻¹.val) →
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt sheet j) (m.node j)) →
      ☆(Fits P F₀) → ☆(Fits P G₀) → (∀ j, |asVec ℝ (columns D).E ω j| ≤ P) →
      CentralDisplay k Y F₀ G₀ ω → Y.Costs k Q → BoundLE (Cost k Q) p →
      NearFlags (sharp k (c + 3)) (F.F 0) (asFlt ℂ (columns D).E F₀) →
      (∃ δ : ℝ, 0 < δ ∧ NearFlags (vague k β δ) G (asFlt ℂ (columns D).E G₀)) →
      (∀ l, st (asVec ℝ (columns D).E ω l) = μ l + st (☆(b.twist) : ★ℝ)) →
      Active.Markers k E μ → GaugeClose (Subpower k) H E.D →
      (∀ ν (θ : ★Spin),
        let z := ☆(swirl ((ℓ i).S true) θ)
        let α := ☆(rootAngle (ℓ i) θ)
        (m.toRegisterModel.recast diskCap width).Rep ((smp ν).at z α)
          (untwist (dyGL T) ((Active.measure m hβ).run B₀
            (({X with F := F.F z} : Case (columns D).E).shift ☆(-b₀.move (j ^ 2)))))) →
      OrientationData.ComesFromEngine ☆(A i) → 1 ≤ c →
      Wide k (OrientationData.margin Q) B₀ → BoundLE Limited p → Holds p k →
      Huge S → S ≤ k → BoundLE p (Subpower (sExp S)) → ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) →
      ((☆(Pt i) : (CircleSeed.after (☆b) ☆(w i) (☆D)).Register ☆(A i)) =
        (a.play ((JointPlan.ProbeState.probeAt sheet P k β F₀ G₀ ω).band B₀)).shift
          (diskCap.lo - rig.lo)) →
      test (admitsUsing r pages b w D W g ℓ C' ε κ Pt φ) i := by
  eventually M =>
  intro _ _ _ _ i c β m hβ width p _ F G H T μ E Y F₀ G₀ ω sheet Q b₀ j B₀ k S X smp a
    hr sound hF hG hw display cost bound active dormant twist markers gauge circle
    warm hc wide low scale large le hp deep target
  let o : OrientationData k β ☆(A i) c := ⟨m, hβ⟩
  have hpow : k = ☆((j ^ 2 : ℕ) : ℝ) := by
    unfold k j
    transfer +merge
    rfl
  obtain ⟨_, _, _, _, costs, rack, near⟩ :=
    ‡(issuedShiftCentre b) o j F G H μ E Y F₀ G₀ ω Q hpow display cost bound active
      dormant twist markers gauge
  have rep := ‡(issued_centre P) m hβ sheet F₀ G₀ ω B₀ T a hr sound
    (by transfer +merge [hF]; exact hF) (by transfer +merge [hG]; exact hG) hw display
    cost wide.1 costs.good near
  refine ‡(admit_issued r pages b w D W g ℓ C' ε κ Pt φ hε hκ) i o width F (dyGL T)
    (X.shift ☆(-b₀.move (j ^ 2))) warm hc costs wide low scale rack rfl (dy_both T)
    large le hp deep _ rep target ?_
  intro z hz ν α ha
  have point : ∃ θ : ★Spin, ☆(swirl ((ℓ i).S true) θ) = z ∧ ☆(rootAngle (ℓ i) θ) = α := by
    transfer +merge [hz, ha]
    exact circle_spin _ hz ha
  obtain ⟨θ, rfl, rfl⟩ := point
  exact circle ν θ

end SectionConjecture.LogBound.SeedEstimates.M5
