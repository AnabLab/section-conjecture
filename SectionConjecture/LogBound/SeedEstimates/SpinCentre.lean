import SectionConjecture.LogBound.SeedEstimates.PlanSpins
import SectionConjecture.LogBound.SeedEstimates.NominatedDisk
import SectionConjecture.LogBound.SeedEstimates.PlanCharts

/-!
# The issued M5 test at the nominated centre

The two probe tapes are those of the actual raw moving blocks. The
active value is exact by analytic saturation. The dormant estimate
compares the reference pick with the displaced mark on this same sheet.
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
open GeometricTree OrdinaryTree MatrixApprox JointPlan.Centres.WireSide
open scoped LaurentSeries

universe v₀

variable [Tangent.Current] {R₁ P₁ ι : Type} [CommRing R₁] [Finite ι]
    {Z : Bare R₁ P₁ ι} {d : GeometricTree.Plan Z.φ Z.root.n Z.root.shot Z.root.flag}
    (v : Z.Window d) (l : d.Charts) (u : d.Curves)
    (ρ : ℕ → P₁) (retained : Set ℕ)
    {I X O : FI} {h t r₀ : ℕ} {π : ℕ → Matrices Z.root.n I X O h t r₀}
    (q : ∀ i, RawBlocks (π i))

local notation "J" => Ix.E (columns Z.root.n)

variable {B : Type} {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type} {sh : d.tree.Code → BlockShape} {data : ℕ → d.tree.Code → PairedData}
    (pages : ∀ i j, BlockPage (fun b => n b × n b) R (sh j) (data i j))
    (b : CentralBand) (w : ℕ → ℕ)
    {A : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A i) GridInputs.cap Unit)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R b K.len → Displaced.Grade (n b))
    (ℓ : ℕ → PrescribedBranch ℂ) (C' : ℕ → ℝ) (ε κ : ℝ)
    (Pt : ∀ i, A i (Band.regionWire (b.band (w i)) Z.root.n).X)

set_option maxHeartbeats 400000 in
/-- Apply the reading on the puncture to the actual analytic continuation.
The probe and the mirrored reset are kept in the same numbered columns. -/
theorem stage_nominated (r : GL Z.root.n.α ℤ)
    (eq : r.val.map (Int.castRingHom ℂ) = v.b.val) (hs : v.Specializes)
    (hr : ∀ p ∈ v.W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < v.r →
      d.read l u p z = push (basisMap ℂ v.order) (push (v.Ψ p z) (std v.deg)))
    (source : ∀ i ∈ retained, v.Source (ρ i) (π i)) (P : ℕ) (hε : 0 < ε) (hκ : 0 < κ) :
    letI : Nonempty P₁ := ⟨ρ 0⟩
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M] [Fintype J]
      {σ : Transport.Scale} {s : GeometricTree.Stage R₁ P₁ σ} {Ctr : Type v₀}
      {I₀ : Type} [Fintype I₀] [DecidableEq I₀] [FrameIx I₀]
      {X₀ : ComparisonFamily σ.diagram I₀} {L : ModuleFlag σ.K⸨X⸩ I₀}
      {D₀ : σ.Pick → GL I₀ (★ℝ)} (ev : Evaluation s.realizes d.tree X₀ L D₀)
      (pk : Ctr → σ.Pick) (y : Ctr → ★P₁) (h₀ : Ctr) {n₀ : ℕ},
      d.budget l u ev pk y n₀ → (OrientationData.margin n₀ : ℝ) ≤ b.reach →
      ∀ i : ★ℕ, test retained i → y h₀ = ☆(ρ i) →
      ∀ {c : ℕ} {β : ★ℝ} (m : GridSystem σ.k ☆(A i) c) (hβ : m.Generic β)
        (width : rig.width = diskCap.width) (wβ : β ∈ Set.Icc σ.b₀ σ.b₁),
      σ.k = ☆((w i ^ 2 : ℕ) : ℝ) → ☆((ℓ i).S true) = σ.k ^ β → ☆((ℓ i).S false) = σ.C * σ.k →
      ∀ (j₀ : Z.root.n.α ≃ J) (e : Z.root.n.α ≃ I₀), Coordinates Z.root.n j₀ →
      Coordinates Z.root.n e → ∀ {p : ★ℝ → Prop} [Alcove p]
        (H : GL J (★ℝ)) (T : GL J (★ℤ_[2])) (μ : J → ℝ)
        (E Y : Case J) (ω : iVec ℝ J) (sheet : Sheet ☆(A i)) {Q : ℕ},
      let f := toTable (m := Z.root.n) r (j₀.symm.trans e).symm
      let back := fromTable (m := Z.root.n) r (j₀.symm.trans e).symm
      let G := push ((f.map zReal).map cxMap) (quiescent (X₀.H (pk h₀)))
      ComparisonGauge (Subpower σ.k) (D₀ (pk h₀)) H (f.map zReal) →
      ComparisonGauge (Subpower σ.k) H (D₀ (pk h₀)) (back.map zReal) →
      let α₀ := ☆(A i)
      let K : Band := ☆(b.preimage (w i))
      ∀ (lw : FuelNode σ d.tree.Code → Wire)
        (ls : ∀ ν, ★(BlockStates (fun b => n b × n b) R α₀) → (lw ν).Register α₀),
      (∀ x, Emits (fun i => pages i x) i diskCap.width (ls (ev.node x))) →
      (∀ ph : ★Spin → σ.Phase β,
        (∀ θ, (ph θ).s = ☆(swirl ((ℓ i).S true) θ) ∧
          (ph θ).τ = ☆(cuspLog (ℓ i) (rootAngle (ℓ i) θ)) ∧
          (ph θ).sector = ☆(phase (ℓ i) (rootAngle (ℓ i) θ)) ∧
          (ph θ).turn = ☆(turn (ℓ i) (rootAngle (ℓ i) θ))) →
        ∀ x, d.fuelMeasured l u x (ev.node x) (y h₀) (pk h₀)
          (m.toRegisterModel.recast diskCap width) (Active.measure m hβ) K wβ
          (fun t : ★(N i) × ★Spin => ph t.2)
          (fun t => ls (ev.node x) (spinSong W g ℓ i t))) →
      let k := σ.k
      let b₀ : ★CentralBand := ☆b
      let j := ☆(w i)
      let B₀ : Band := ☆(b₀.band j)
      let F₀ : iFlt ℂ J := ✧((q i).activeMoving)
      let G₀ : iFlt ℂ J := ✧((q i).dormantMoving)
      let S := ☆((ℓ i).S true)
      ∀ a : Relabel (B₀.line J) (B₀.line J),
      a.Mirrors (B₀.pMap T⁻¹.val) →
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt sheet j) (m.node j)) →
      ☆(Fits P F₀) → ☆(Fits P G₀) → (∀ j, |asVec ℝ J ω j| ≤ P) →
      CentralDisplay k Y F₀ G₀ ω → Y.Costs k Q → BoundLE (Cost k Q) p →
      (∃ δ : ℝ, 0 < δ ∧ NearFlags (vague k β δ) G (asFlt ℂ J G₀)) →
      (∀ l, st (asVec ℝ J ω l) = μ l + st (☆(b.twist) : ★ℝ)) →
      Active.Markers k E μ → GaugeClose (Subpower k) H E.D →
      OrientationData.ComesFromEngine ☆(A i) → 1 ≤ c →
      (OrientationData.margin Q : ℝ) ≤ b.reach → BoundLE Limited p → Holds p k →
      Huge S → S ≤ k → BoundLE p (Subpower (sExp S)) → ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) →
      ((☆(Pt i) : (CircleSeed.after (☆b) ☆(w i) (☆Z.root.n)).Register ☆(A i)) =
        (a.play ((JointPlan.ProbeState.probeAt sheet P k β F₀ G₀ ω).band B₀)).shift
          (diskCap.lo - rig.lo)) →
      test (admits d.tree.recipe pages b w Z.root.n W g ℓ C' ε κ Pt) i := by
  let : Nonempty P₁ := ⟨ρ 0⟩
  eventually M =>
  intro _ _ _ _ σ s Ctr I₀ _ _ _ X₀ L D₀ ev pk y h₀ n₀ budget space i hi hy c β m hβ width
    wβ hk sample cusp j₀ e hj he p _ H T μ E Y ω sheet Q f back G fwd bwd α₀ K lw ls emits
    leaves k b₀ j B₀ F₀ G₀ S a rev sound hF hG hw display cost bound dorm twist mark gauge
    warm hc room low scale large le hp deep target
  obtain ⟨_, _, F, zero, active⟩ :=
    ‡(v.nominated_disk hs (d.read l u) hr ρ retained source q) low i hi
  have agree : ∀ z, z ≠ 0 → InSmallDisc p z →
      F.F z = asFlt ℂ J ✧(push v.b.val (d.read l u ⬡(y h₀) z)) := by
    intro z hz small
    refine (active z hz small).trans ?_
    rw [hy]
    congr 1
    transfer +merge
    rfl
  have reads := ‡(plan_spins d l u pages b w W g ℓ r v.b eq) ev pk y h₀ budget space i m
    hβ width wβ hk sample cusp j₀ e hj he F H T E μ hp agree fwd bwd mark gauge lw ls emits leaves
  have : Giant (sExp k) := ⟨m.huge_k.exp⟩
  exact ‡(stage_spins d.tree.recipe pages b w Z.root.n W g ℓ C' ε κ Pt P hε hκ)
    i hk m hβ width F G H T μ E Y F₀ G₀ ω sheet a reads rev sound hF hG hw display cost bound
    (by rw [zero]; exact NearFlags.refl _) dorm twist mark gauge warm hc room low scale
    large le hp deep target

end SectionConjecture.LogBound.SeedEstimates.M5
