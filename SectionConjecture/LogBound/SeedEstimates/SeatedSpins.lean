import SectionConjecture.LogBound.SeedEstimates.SelectedFuel
import SectionConjecture.LogBound.SeedEstimates.SpinSheet

/-!
# The fuel inputs of the nominated test

The antidiagonal of the grid supplies the song. Fix the selected flags
and their occurrences before reading the labels. This gives both of
the page hypotheses of the test, at the actual width.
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
open GeometricTree OrdinaryTree FlagGeneration LeafSeat
open scoped LaurentSeries

universe v

variable [Tangent.Current] {R P : Type} [CommRing R]
    {φ : P → R →+* ℂ} {D : FI} {B : P → PointComparison D}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ D}
    (d : Plan φ D B F) (l : d.Charts) (u : d.Curves)
    {B₀ : Type} {n : B₀ → Type} [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R₀ : B₀ → ℕ → Type} (b : CentralBand) (w : ℕ → ℕ)
    (seats : Allocation d.tree (fun b => FI.of (n b × n b)) R₀ (fun i => b.preimage (w i)))
    {A : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A i) GridInputs.cap Unit)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R₀ b K.len → Displaced.Grade (n b))
    (ℓ : ℕ → PrescribedBranch ℂ)

set_option maxHeartbeats 400000 in
/-- The two inputs use the very same pair of registers at each occurrence. -/
theorem seated_spins :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} {s : GeometricTree.Stage R P S} {Ctr : Type v}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {L : ModuleFlag S.K⸨X⸩ I}
      {D₀ : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X L D₀)
      (pk : Ctr → S.Pick) (y : Ctr → ★P) (c : Ctr) (Φ : d.tree.VertexFrames S Ctr)
      {n₀ q : ℕ}, d.atFuel l u y ev Φ → ev.VertexCosts pk Φ n₀ → q ≤ n₀ →
      (OrientationData.margin n₀ : ℝ) ≤ b.reach →
      ∀ (i : ★ℕ) {a : ℕ} {β : ★ℝ} (m : GridSystem S.k ☆(A i) a) (hβ : m.Generic β)
        (width : rig.width = diskCap.width) (wβ : β ∈ Set.Icc S.b₀ S.b₁),
      S.k = ☆((w i ^ 2 : ℕ) : ℝ) → OrientationData.ComesFromEngine ☆(A i) →
      OnSheet W i m.W →
      let f := fun t : ★(N i) × ★Spin => ☆(spinFlags g ℓ i ⬡(t.1) ⬡(t.2))
      (∀ ph : ★Spin → S.Phase β,
        (∀ θ, (ph θ).s = ☆(swirl ((ℓ i).S true) θ) ∧
          (ph θ).τ = ☆(cuspLog (ℓ i) (rootAngle (ℓ i) θ)) ∧
          (ph θ).sector = ☆(phase (ℓ i) (rootAngle (ℓ i) θ)) ∧
          (ph θ).turn = ☆(turn (ℓ i) (rootAngle (ℓ i) θ))) →
        ∀ x (t : ★(N i) × ★Spin), ∃ g₀, NoteAt pk (ev.node x) (d.tree.leafFlags Φ ev.node x) a q c wβ
          (ph t.2) (placed (ev.node_spec x).2.1 (seats x) i (f t)) g₀) →
      let α₀ := ☆(A i)
      let K : Band := ☆(b.preimage (w i))
      let ls (ν : FuelNode S d.tree.Code) := (seats ν.tag).source (a := α₀) i diskCap
      (∀ x, Emits (seats x).page i diskCap.width (ls (ev.node x))) ∧
      ∀ ph : ★Spin → S.Phase β,
        (∀ θ, (ph θ).s = ☆(swirl ((ℓ i).S true) θ) ∧
          (ph θ).τ = ☆(cuspLog (ℓ i) (rootAngle (ℓ i) θ)) ∧
          (ph θ).sector = ☆(phase (ℓ i) (rootAngle (ℓ i) θ)) ∧
          (ph θ).turn = ☆(turn (ℓ i) (rootAngle (ℓ i) θ))) →
        ∀ x, d.fuelMeasured l u x (ev.node x) (y c) (pk c)
          (m.toRegisterModel.recast diskCap width) (Active.measure m hβ) K wβ
          (fun t : ★(N i) × ★Spin => ph t.2)
          (fun t => ls (ev.node x) (spinSong W g ℓ i t)) := by
  have em := fun i => (seats i).emitsSource
  unfold EmitsSource at em
  have allE := Filter.eventually_all.mpr em
  eventually M =>
  intro _ _ _ S s Ctr I _ _ _ X L D₀ ev pk y c Φ n₀ q fuel costs hq room i a β m hβ width
    wβ height warm sheet f notes α₀ K ls
  refine ⟨fun x => ‡allE x i diskCap ‡diskCap_lo, ?_⟩
  intro ph labels x
  have pow : S.k = ☆((⬡(☆(w i)) ^ 2 : ℕ) : ℝ) := by
    rw [height]
    transfer +merge
    rfl
  have ks : K = ☆(b.preimage ⬡(☆(w i))) := by
    unfold K
    transfer +merge
    rfl
  have wide : Wide S.k (OrientationData.margin n₀) K := by
    rw [ks]
    exact (‡(CentralBand.wide_both b) ☆(w i) pow m.huge_k _ room).2
  let o : OrientationData S.k β ☆(A i) a := ⟨m, hβ⟩
  have he := ‡(spinSong_on_sheet W g ℓ) i m.W sheet
  have equal : spinSong W g ℓ i = fun j =>
      song (I := fun b => FI.of (n b × n b)) (R := R₀) o.W (f j) := funext he
  rw [equal]
  exact (‡(Plan.atFuel.seated d l u seats) ev pk y Φ fuel costs hq o width i ‡diskCap_lo
    warm wide c wβ (fun j : ★(N i) × ★Spin => ph j.2) f (notes ph labels)).2 x

end SectionConjecture.LogBound.SeedEstimates.M5
