import SectionConjecture.LogBound.SeedEstimates.StageIssued
import SectionConjecture.LogBound.SeedEstimates.PreimageRoom
import SectionConjecture.LogBound.SeedEstimates.IssuedPhases

/-!
# The M5 test from one reading on all spins

The marked samples form a product with the same pair of circles for
every mark. A single emitted page is read at every entry. At the
displayed band the probe uses its own margin and the same finite reset.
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

variable [Tangent.Current] {B : Type} {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type} {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : ℕ → Λ → PairedData}
    (pages : ∀ i l, BlockPage (fun b => n b × n b) R (sh l) (data i l))
    (b : CentralBand) (w : ℕ → ℕ) (D : FI)
    {A : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A i) GridInputs.cap Unit)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R b K.len → Displaced.Grade (n b))
    (ℓ : ℕ → PrescribedBranch ℂ) (C' : ℕ → ℝ) (ε κ : ℝ)
    (Pt : ∀ i, A i (Band.regionWire (b.band (w i)) D).X)


local notation "I₀" => fun b => n b × n b
local notation "page₀" => fun j => r.page (b.preimage (w j)) (pages j)

/-- The actual input at a full label, with both the mark and the root angle. -/
def spinSong [M : World] (i : ★ℕ) (j : ★(N i) × ★Spin) :
    let a := ☆(A i)
    ★(BlockStates (I₀) R a) :=
  atSong (R := R) (Ib := I₀) (a := ☆(A i)) ☆(directNotes (R := fun _ => R) W g i ⬡(j.1))
    ☆(swirl ((ℓ i).S true) ⬡(j.2)) ☆(rootAngle (ℓ i) ⬡(j.2))

/-- The good cases and readings on a single emitted page before the shift. -/
def OnSpins [M : World] [Arith M] [BandRules M] [Fintype (columns D).E] [DecidableEq (columns D).E]
    (i : ★ℕ) {c : ℕ} {β k : ★ℝ}
    (m : GridSystem k ☆(A i) c) (hβ : m.Generic β) (width : rig.width = diskCap.width)
    {p : ★ℝ → Prop} [Alcove p] (F : AnalyticFrame p (columns D).E)
    (G : Tape (★ℂ) (columns D).E) (H : GL (columns D).E (★ℝ))
    (T : GL (columns D).E (★ℤ_[2])) : Prop :=
  let V := fun j : ★(N i) × ★Spin =>
    (⟨F.F ☆(swirl ((ℓ i).S true) ⬡(j.2)), G, H⟩ : Case (columns D).E)
  let b₀ : ★CentralBand := ☆b
  let w₀ := ☆(w i)
  let a := ☆(A i)
  ∃ (U : Wire) (x : ★(BlockStates (I₀) R a) → U.Register a),
    Emits (page₀) i diskCap.width x ∧
    (∀ j, (V j).Good k) ∧
    Reads (m.toRegisterModel.recast diskCap width) (fun j => x (spinSong W g ℓ i j))
      (fun j => untwist (dyGL T) ((Active.measure m hβ).run ☆(b₀.preimage w₀) (V j)))

set_option maxHeartbeats 400000 in
/-- Restore the probe on the displayed band after one reading over all the spins. -/
theorem stage_spins (P : ℕ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype (columns D).E] [DecidableEq (columns D).E]
      (i : ★ℕ) {c : ℕ} {β : ★ℝ}
      {k : ★ℝ} (_hk : k = ☆((w i ^ 2 : ℕ) : ℝ))
      (m : GridSystem k ☆(A i) c) (hβ : m.Generic β)
      (width : rig.width = diskCap.width)
      {p : ★ℝ → Prop} [Alcove p] (F : AnalyticFrame p (columns D).E)
      (G : Tape (★ℂ) (columns D).E) (H : GL (columns D).E (★ℝ))
      (T : GL (columns D).E (★ℤ_[2])) (μ : (columns D).E → ℝ)
      (E Y : Case (columns D).E) (F₀ G₀ : iFlt ℂ (columns D).E) (ω : iVec ℝ (columns D).E)
      (sheet : Sheet ☆(A i)) {Q : ℕ},
      let b₀ : ★CentralBand := ☆b
      let j := ☆(w i)
      let B₀ : Band := ☆(b₀.band j)
      let S := ☆((ℓ i).S true)
      ∀ a : Relabel (B₀.line (columns D).E) (B₀.line (columns D).E),
      OnSpins r pages b w D W g ℓ i m hβ width F G H T →
      a.Mirrors (B₀.pMap T⁻¹.val) →
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt sheet j) (m.node j)) →
      ☆(Fits P F₀) → ☆(Fits P G₀) → (∀ j, |asVec ℝ (columns D).E ω j| ≤ P) →
      CentralDisplay k Y F₀ G₀ ω → Y.Costs k Q → BoundLE (Cost k Q) p →
      NearFlags (sharp k (c + 3)) (F.F 0) (asFlt ℂ (columns D).E F₀) →
      (∃ δ : ℝ, 0 < δ ∧ NearFlags (vague k β δ) G (asFlt ℂ (columns D).E G₀)) →
      (∀ l, st (asVec ℝ (columns D).E ω l) = μ l + st (☆(b.twist) : ★ℝ)) →
      Active.Markers k E μ → GaugeClose (Subpower k) H E.D →
      OrientationData.ComesFromEngine ☆(A i) → 1 ≤ c →
      (OrientationData.margin Q : ℝ) ≤ b.reach → BoundLE Limited p → Holds p k →
      Huge S → S ≤ k → BoundLE p (Subpower (sExp S)) → ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) →
      ((☆(Pt i) : (CircleSeed.after (☆b) ☆(w i) (☆D)).Register ☆(A i)) =
        (a.play ((JointPlan.ProbeState.probeAt sheet P k β F₀ G₀ ω).band B₀)).shift
          (diskCap.lo - rig.lo)) →
      test (admits r pages b w D W g ℓ C' ε κ Pt) i := by
  eventually M =>
  intro _ _ _ _ i c β k hk m hβ width p _ F G H T μ E Y F₀ G₀ ω sheet Q b₀ j B₀ S a
    root hr sound hF hG hw display cost bound active dormant twist markers gauge warm hc room
    low scale large le hp deep target
  subst k
  obtain ⟨U, x, emits, good, reads⟩ := root
  have hpow : ☆((w i ^ 2 : ℕ) : ℝ) = ☆((j ^ 2 : ℕ) : ℝ) := by
    unfold j
    transfer +merge
    rfl
  have wide : Wide ☆((w i ^ 2 : ℕ) : ℝ) (OrientationData.margin Q) B₀ := by
    have e : B₀ = ☆(b.band j) := by
      unfold B₀ b₀
      transfer +merge
      rfl
    rw [e]
    exact (‡(CentralBand.wide_both b) j hpow m.huge_k _ room).1
  let z := fun j : ★(N i) × ★Spin => ☆(swirl ((ℓ i).S true) ⬡(j.2))
  let angle := fun j : ★(N i) × ★Spin => ☆(rootAngle (ℓ i) ⬡(j.2))
  refine ‡(stage_issued r pages b w D W g ℓ C' ε κ Pt P hε hκ) i m hβ width F G H T μ E Y
    F₀ G₀ ω sheet z Prod.fst angle a x emits hr sound hF hG hw display cost wide.1 bound
    active dormant twist markers gauge good reads ?_ warm hc wide low scale large le hp deep target
  intro s hs ν α ha
  have point : ∃ θ : ★Spin, ☆(swirl ((ℓ i).S true) θ) = s ∧ ☆(rootAngle (ℓ i) θ) = α := by
    transfer +merge [hs, ha]
    exact circle_spin _ hs ha
  obtain ⟨θ, he, he'⟩ := point
  exact ⟨(ν, θ), he, rfl, he'⟩

end SectionConjecture.LogBound.SeedEstimates.M5
