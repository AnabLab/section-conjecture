import SectionConjecture.LogBound.SeedEstimates.PlanSpins
import SectionConjecture.LogBound.SeedEstimates.SpinSheet

/-!
# Place an already measured page on the displayed spins

Fix the basis, gauge and finite reset on the root frame. The input page
uses the full spin and lifting labels of the actual ordinary grid. Its
measured dormant flag can be taken at a displaced centre.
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
    (pages : ∀ i x, BlockPage n R₀ (sh x) (data i x))
    (b : CentralBand) (w : ℕ → ℕ)
    {A : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A i) GridInputs.cap Unit)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R₀ b K.len → ℂ → ℝ → Smooth (n b))
    (ℓ : ℕ → PrescribedBranch ℂ)

local notation "J" => Ix.E (columns D)

theorem root_spins (r : GL D.α ℤ) (b₁ : GL D.α ℂ) (eq : r.val.map (Int.castRingHom ℂ) = b₁.val) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M] [Fintype J] [DecidableEq J]
      {S : Transport.Scale} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      (X : ComparisonFamily S.diagram I) (D₀ : S.Pick → GL I (★ℝ))
      (pick : S.Pick) (y : ★P),
      ∀ (i : ★ℕ) {a : ℕ} {β : ★ℝ} (m : GridSystem S.k ☆(A i) a) (hβ : m.Generic β)
        (width : rig.width = diskCap.width),
      OnSheet W i m.W → ☆((ℓ i).S true) = S.k ^ β → ☆((ℓ i).S false) = S.C * S.k →
      ∀ (j : D.α ≃ J) (e : D.α ≃ I), Coordinates D j → Coordinates D e →
      ∀ {p : ★ℝ → Prop} [Alcove p] (A₀ : AnalyticFrame p J)
        (H : GL J (★ℝ)) (T : GL J (★ℤ_[2])) (E : Case J) (μ : J → ℝ),
      let f := toTable (m := D) r (j.symm.trans e).symm
      let q := fromTable (m := D) r (j.symm.trans e).symm
      let G := push ((f.map zReal).map cxMap) (quiescent (X.H (pick)))
      BoundLE p (Subpower (sExp ☆((ℓ i).S true))) →
      (∀ z, z ≠ 0 → InSmallDisc p z →
        A₀.F z = asFlt ℂ J ✧(push b₁.val (d.read l u y z))) →
      ComparisonGauge (Subpower S.k) (D₀ (pick)) H (f.map zReal) →
      ComparisonGauge (Subpower S.k) H (D₀ (pick)) (q.map zReal) →
      Active.Markers S.k E μ → GaugeClose (Subpower S.k) H E.D →
      let α₀ := ☆(A i)
      let K : Band := ☆(b.preimage (w i))
      Valid S.k K →
      (∀ ph : ★Spin → S.Phase β,
        (∀ θ, (ph θ).s = ☆(swirl ((ℓ i).S true) θ) ∧
          (ph θ).sector = ☆(phase (ℓ i) (rootAngle (ℓ i) θ)) ∧
          (ph θ).turn = ☆(turn (ℓ i) (rootAngle (ℓ i) θ))) →
        ∃ (U : Wire) (out : ★(BlockStates n R₀ α₀) → U.Register α₀),
          Emits (fun j => d.tree.recipe.page (b.preimage (w j)) (pages j)) i diskCap.width out ∧
          d.rootMeasured l u y pick X D₀ (m.toRegisterModel.recast diskCap width) (Active.measure m hβ)
            K (fun j : ★(N i) × ★Spin => ph j.2)
            (fun j => out (LeafSeat.song (I := fun b => FI.of (n b)) (R := R₀) m.W ☆(flagsAt g ℓ i ⬡(j.1) ⬡(j.2))))) →
      OnSpins d.tree.recipe pages b w D W g ℓ i m hβ width A₀ G H T := by
  let : Nonempty (PrescribedBranch ℂ) := ⟨ℓ 0⟩
  eventually M =>
  intro _ _ _ _ _ S I _ _ _ X D₀ pick y i a β m hβ width sheet sample cusp j e hj he
    p _ A₀ H T E μ f q G sub active fwd rev mark gauge α₀ K valid page
  let w₀ := ☆(w i)
  let b₀ : ★CentralBand := ☆b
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
  obtain ⟨U, x, emit, root⟩ := page ph fun θ => ⟨(labels θ).1, (labels θ).2.2⟩
  have song := ‡(spinSong_on_sheet W g ℓ) i m.W sheet
  have readSpin : d.rootMeasured l u y pick X D₀ (m.toRegisterModel.recast diskCap width)
      (Active.measure m hβ) K ψ (fun j => x (spinSong W g ℓ i j)) := by
    simp_rw [song]
    exact root
  rw [sample] at sub
  obtain ⟨good, read⟩ := ‡(Plan.rootMeasured.place d l u r b₁ eq) j e hj he y pick X D₀
    _ _ K ψ (fun t => x (spinSong W g ℓ i t)) A₀ G H T E μ readSpin valid sub active rfl fwd rev
    mark gauge
  have kb : ☆(b₀.preimage w₀) = K := by
    unfold b₀ K w₀
    transfer +merge
    rfl
  refine ⟨U, x, emit, fun t => ?_, ?_⟩
  · dsimp only
    rw [← (labels t.2).1]
    exact good t
  · rw [kb]
    refine read.congr fun t => ?_
    dsimp only [ψ]
    rw [(labels t.2).1]

end SectionConjecture.LogBound.SeedEstimates.M5
