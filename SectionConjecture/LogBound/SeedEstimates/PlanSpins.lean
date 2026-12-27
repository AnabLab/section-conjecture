import SectionConjecture.LogBound.SeedEstimates.SpinPage
import SectionConjecture.LogBound.SeedEstimates.DisplayReading
import SectionConjecture.LogBound.SeedEstimates.PlanBudget

/-!
# The issued page at the two actual depths

The fuel measurements are taken in the ordered occurrences of one
evaluation. Use the full spin on the prescribed branch, the same song
at each occurrence and the same integral basis on both flags at the root.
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
open GeometricTree OrdinaryTree FlagGeneration
open scoped LaurentSeries

universe v

variable [Tangent.Current] {R P : Type} [CommRing R]
    {φ : P → R →+* ℂ} {D : FI} {B : P → PointComparison D}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ D}
    (d : Plan φ D B F) (l : d.Charts) (u : d.Curves)
    {B₀ : Type} {n : B₀ → Type} [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R₀ : B₀ → ℕ → Type} {sh : d.tree.Code → BlockShape} {data : ℕ → d.tree.Code → PairedData}
    (pages : ∀ i x, BlockPage (fun b => n b × n b) R₀ (sh x) (data i x))
    (b : CentralBand) (w : ℕ → ℕ)
    {A : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A i) GridInputs.cap Unit)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R₀ b K.len → Displaced.Grade (n b))
    (ℓ : ℕ → PrescribedBranch ℂ)

local notation "J" => Ix.E (columns D)

set_option maxHeartbeats 400000 in
/-- One reading of the actual preimage page suffices for the product of
all marks and all spins. The basis change and finite reset are fixed. -/
theorem plan_spins (r : GL D.α ℤ) (b₁ : GL D.α ℂ) (eq : r.val.map (Int.castRingHom ℂ) = b₁.val) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M] [Fintype J] [DecidableEq J]
      {S : Transport.Scale} {s : GeometricTree.Stage R P S} {Ctr : Type v}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {L : ModuleFlag S.K⸨X⸩ I}
      {D₀ : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X L D₀)
      (pk : Ctr → S.Pick) (y : Ctr → ★P) (c : Ctr) {n₀ : ℕ},
      d.budget l u ev pk y n₀ → (OrientationData.margin n₀ : ℝ) ≤ b.reach →
      ∀ (i : ★ℕ) {a : ℕ} {β : ★ℝ} (m : GridSystem S.k ☆(A i) a) (hβ : m.Generic β)
        (width : rig.width = diskCap.width) (wβ : β ∈ Set.Icc S.b₀ S.b₁),
      S.k = ☆((w i ^ 2 : ℕ) : ℝ) → ☆((ℓ i).S true) = S.k ^ β → ☆((ℓ i).S false) = S.C * S.k →
      ∀ (j : D.α ≃ J) (e : D.α ≃ I), Coordinates D j → Coordinates D e →
      ∀ {p : ★ℝ → Prop} [Alcove p] (A₀ : AnalyticFrame p J)
        (H : GL J (★ℝ)) (T : GL J (★ℤ_[2])) (E : Case J) (μ : J → ℝ),
      let f := toTable (m := D) r (j.symm.trans e).symm
      let q := fromTable (m := D) r (j.symm.trans e).symm
      let G := push ((f.map zReal).map cxMap) (quiescent (X.H (pk c)))
      BoundLE p (Subpower (sExp ☆((ℓ i).S true))) →
      (∀ z, z ≠ 0 → InSmallDisc p z →
        A₀.F z = asFlt ℂ J ✧(push b₁.val (d.read l u ⬡(y c) z))) →
      ComparisonGauge (Subpower S.k) (D₀ (pk c)) H (f.map zReal) →
      ComparisonGauge (Subpower S.k) H (D₀ (pk c)) (q.map zReal) →
      Active.Markers S.k E μ → GaugeClose (Subpower S.k) H E.D →
      let α₀ := ☆(A i)
      let K : Band := ☆(b.preimage (w i))
      ∀ (lw : FuelNode S d.tree.Code → Wire)
        (ls : ∀ ν, ★(BlockStates (fun b => n b × n b) R₀ α₀) → (lw ν).Register α₀),
      (∀ x, Emits (fun i => pages i x) i diskCap.width (ls (ev.node x))) →
      (∀ ph : ★Spin → S.Phase β,
        (∀ θ, (ph θ).s = ☆(swirl ((ℓ i).S true) θ) ∧
          (ph θ).τ = ☆(cuspLog (ℓ i) (rootAngle (ℓ i) θ)) ∧
          (ph θ).sector = ☆(phase (ℓ i) (rootAngle (ℓ i) θ)) ∧
          (ph θ).turn = ☆(turn (ℓ i) (rootAngle (ℓ i) θ))) →
        ∀ x, d.fuelMeasured l u x (ev.node x) (y c) (pk c)
          (m.toRegisterModel.recast diskCap width) (Active.measure m hβ) K wβ
          (fun t : ★(N i) × ★Spin => ph t.2)
          (fun t => ls (ev.node x) (spinSong W g ℓ i t))) →
      OnSpins d.tree.recipe pages b w D W g ℓ i m hβ width A₀ G H T := by
  let : Nonempty (PrescribedBranch ℂ) := ⟨ℓ 0⟩
  eventually M =>
  intro _ _ _ _ _ S s Ctr I _ _ _ X L D₀ ev pk y c n₀ budget room i a β m hβ width wβ
    height sample cusp j e hj he p _ A₀ H T E μ f q G sub active fwd rev mark gauge α₀ K lw ls
    emits leaves
  let w₀ := ☆(w i)
  let b₀ : ★CentralBand := ☆b
  have pow : S.k = ☆((w₀ ^ 2 : ℕ) : ℝ) := by
    rw [height]
    unfold w₀
    transfer +merge
    rfl
  have ks : K = ☆(b.preimage w₀) := by
    unfold K w₀
    transfer +merge
    rfl
  have wide : Wide S.k (OrientationData.margin n₀) K := by
    rw [ks]
    exact (‡(CentralBand.wide_both b) w₀ pow m.huge_k _ room).2
  have sample' : ☆((⬡(☆(ℓ i))).S true) = S.k ^ β := by
    rw [← sample]
    transfer +merge
    rfl
  have cusp' : ☆((⬡(☆(ℓ i))).S false) = S.C * S.k := by
    rw [← cusp]
    transfer +merge
    rfl
  obtain ⟨ph, hph, -⟩ := ‡circle_phases ☆(ℓ i) S β sample' cusp'
  have labels (θ : ★Spin) : (ph θ).s = ☆(swirl ((ℓ i).S true) θ) ∧
      (ph θ).τ = ☆(cuspLog (ℓ i) (rootAngle (ℓ i) θ)) ∧
      (ph θ).sector = ☆(phase (ℓ i) (rootAngle (ℓ i) θ)) ∧
      (ph θ).turn = ☆(turn (ℓ i) (rootAngle (ℓ i) θ)) := by
    obtain ⟨za, zb, zc, zd⟩ := hph θ
    rw [za, zb, zc, zd]
    transfer +merge
    exact ⟨rfl, rfl, rfl, rfl⟩
  let ψ := fun t : ★(N i) × ★Spin => ph t.2
  obtain ⟨x, page, root⟩ := ‡(Plan.budget.page (d := d) (l := l) (u := u)
      (fun i => b.preimage (w i)) (fun x i => pages i x)) ev pk y budget
    (m.toRegisterModel.recast diskCap width) (Active.measure m hβ) (π := i)
    ‡diskCap_lo (K := K) rfl wide c wβ ψ (spinSong W g ℓ i) lw ls emits (leaves ph labels)
  rw [sample] at sub
  obtain ⟨good, read⟩ := ‡(Plan.rootMeasured.place d l u r b₁ eq) j e hj he (y c) (pk c) X D₀
    _ _ K ψ (fun t => x (spinSong W g ℓ i t)) A₀ G H T E μ root wide.1 sub active rfl fwd rev
    mark gauge
  have kb : ☆(b₀.preimage w₀) = K := by
    unfold b₀ K w₀
    transfer +merge
    rfl
  refine ⟨_, x, page, fun t => ?_, ?_⟩
  · dsimp only
    rw [← (labels t.2).1]
    exact good t
  · rw [kb]
    refine read.congr fun t => ?_
    dsimp only [ψ]
    rw [(labels t.2).1]

end SectionConjecture.LogBound.SeedEstimates.M5
