import SectionConjecture.LogBound.SeedEstimates.ShiftDormant
import SectionConjecture.LogBound.SeedEstimates.DisplayGauges
import SectionConjecture.LogBound.JointPlan.Centres.BlockProbe

/-!
# The issued page with the displaced grading

Use the centre of the nominated analytic disk on the same labels as
the spin measurements. Transport the measured weight once, then read
the two exact flags of the raw moving block on the given sheet.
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
    (pages : ∀ i j, BlockPage n R (sh j) (data i j))
    (b : CentralBand) (w : ℕ → ℕ)
    {A : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A i) GridInputs.cap Unit)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R b K.len → ℂ → ℝ → Smooth (n b))
    (ℓ : ℕ → PrescribedBranch ℂ) (C' : ℕ → ℝ) (ε κ : ℝ)
    (Pt : ∀ i, A i (Band.regionWire (b.band (w i)) Z.root.n).X)

set_option maxHeartbeats 400000 in
/-- The page producer may use any analytic continuation with the
prescribed punctured values. Both centre equations follow from the
ordinary source at this very mark. -/
theorem stage_shifted (r : GL Z.root.n.α ℤ)
    (eq : r.val.map (Int.castRingHom ℂ) = v.b.val)
    (wt : Z.root.n.α → ℤ)
    (adapt : Z.root.weight.map (r.val.map (Int.castRingHom ℚ)) = std (-wt))
    (hs : v.Specializes)
    (hr : ∀ p ∈ v.W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < v.r →
      d.read l u p z = push (basisMap ℂ v.order) (push (v.Ψ p z) (std v.deg)))
    (source : ∀ i ∈ retained, v.Source (ρ i) (π i)) (P : ℕ) (hε : 0 < ε) (hκ : 0 < κ) :
    letI : Nonempty P₁ := ⟨ρ 0⟩
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [Fintype J]
      {I₀ : Type} [Fintype I₀] [DecidableEq I₀] [FrameIx I₀]
      (i : ★ℕ), test retained i →
      ∀ (y : ★P₁) (Hc : GL I₀ (★ℂ)) (D : GL I₀ (★ℝ)),
      y = ☆(ρ i) → GradingAt Z.root.shot y Hc →
      ∀ {k : ★ℝ} {c : ℕ} {β : ★ℝ} (m : GridSystem k ☆(A i) c) (hβ : m.Generic β)
        (width : rig.width = diskCap.width), k = ☆((w i ^ 2 : ℕ) : ℝ) →
      ∀ (j₀ : Z.root.n.α ≃ J) (e : Z.root.n.α ≃ I₀), Coordinates Z.root.n j₀ →
      Coordinates Z.root.n e →
      Matches (Subpower k) (rootK k) (Z.root.weight.map (basisMap ℚ e)) D →
      ∀ {p : ★ℝ → Prop} [Alcove p] (T : GL J (★ℤ_[2])) (ω : iVec ℝ J) (sheet : Sheet ☆(A i)),
      let f := toTable (m := Z.root.n) r (j₀.symm.trans e).symm
      let back := fromTable (m := Z.root.n) r (j₀.symm.trans e).symm
      let G := push ((f.map zReal).map cxMap) (quiescent Hc)
      let μ := fun l => (wt (j₀.symm l) : ℝ) / 2
      (∀ (F : AnalyticFrame p J) (H : GL J (★ℝ)) (E : Case J),
        (∀ z, z ≠ 0 → InSmallDisc p z →
          F.F z = asFlt ℂ J ✧(push v.b.val (d.read l u ⬡y z))) →
        ComparisonGauge (Subpower k) D H (f.map zReal) →
        ComparisonGauge (Subpower k) H D (back.map zReal) →
        Active.Markers k E μ → GaugeClose (Subpower k) H E.D →
        OnSpins d.tree.recipe pages b w Z.root.n W g ℓ i m hβ width F G H T) →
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
      BoundLE (Cost k P) p →
      (∀ l, st (asVec ℝ J ω l) = μ l + st (☆(b.twist) : ★ℝ)) →
      OrientationData.ComesFromEngine ☆(A i) → 1 ≤ c →
      (OrientationData.margin P : ℝ) ≤ b.reach → BoundLE Limited p → Holds p k →
      Huge S → S ≤ k → BoundLE p (Subpower (sExp S)) → ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) →
      ((☆(Pt i) : (CircleSeed.after (☆b) ☆(w i) (☆Z.root.n)).Register ☆(A i)) =
        (a.play ((JointPlan.ProbeState.probeAt sheet P k β F₀ G₀ ω).band B₀)).shift
          (diskCap.lo - rig.lo)) →
      test (admits d.tree.recipe pages b w Z.root.n W g ℓ C' ε κ Pt) i := by
  let : Nonempty P₁ := ⟨ρ 0⟩
  eventually M =>
  intro _ _ _ I₀ _ _ _ i hi y Hc D hy grade k c β m hβ width hk j₀ e hj he matched
    p _ T ω sheet f back G μ spins b₀ j B₀ F₀ G₀ S a rev sound hF hG hw bound twist
    warm hc room low scale large le hp deep target
  obtain ⟨_, _, F, zero, active⟩ :=
    ‡(v.nominated_disk hs (d.read l u) hr ρ retained source q) low i hi
  have agree : ∀ z, z ≠ 0 → InSmallDisc p z →
      F.F z = asFlt ℂ J ✧(push v.b.val (d.read l u ⬡y z)) := by
    intro z hz small
    refine (active z hz small).trans ?_
    rw [hy]
    congr 1
    transfer +merge
    rfl
  obtain ⟨H, E, fwd, bwd, mark, gauge⟩ :=
    ‡(display_gauges Z.root.weight wt r adapt) j₀ e hj D m.huge_k matched
  have reads := spins F H E agree fwd bwd mark gauge
  have dorm : G = asFlt ℂ J G₀ :=
    ‡(v.nominated_dormant hs ρ retained source q r eq) i hi j₀ e hj he hy grade
  obtain ⟨Y, ya, yd, ym, cost, _⟩ :=
    ‡(JointPlan.ProbeState.exists_block P) J m hβ sheet F₀ G₀ ω B₀ sound
      (by transfer +merge [hF]; exact hF) (by transfer +merge [hG]; exact hG) hw
  have : Giant (sExp k) := ⟨m.huge_k.exp⟩
  have : Giant (swell k β) := (show OrientationData k β ☆(A i) c from ⟨m,hβ⟩).giant'
  exact ‡(stage_spins d.tree.recipe pages b w Z.root.n W g ℓ C' ε κ Pt P hε hκ)
    i hk m hβ width F G H T μ E Y F₀ G₀ ω sheet a reads rev sound hF hG hw
    ⟨ya, yd, ym⟩ cost bound (by rw [zero]; exact NearFlags.refl _)
    ⟨1, one_pos, by rw [dorm]; exact NearFlags.refl _⟩ twist mark gauge warm hc room low scale
    large le hp deep target

end SectionConjecture.LogBound.SeedEstimates.M5
