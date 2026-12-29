import SectionConjecture.LogBound.JointPlan.Centres.HeldMovement
import SectionConjecture.LogBound.SeedEstimates.RetainedAmbientFlags
import SectionConjecture.LogBound.SeedEstimates.ShiftedPage

/-!
# Measuring a nominated probe from its held mark

The analytic disk and the grading use the source at the physical mark.
The grid measures the two original moving tapes. The same short leg
controls both changes of columns, at the depth of the retained sample.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Filter
open FlagInterpolation hiding ht Maps
open JointPlan.Centres.WireSide
open Active.Stage (test)
open ScalarCopy.Labels (columns)

set_option maxHeartbeats 400000 in
/-- The grid scale exceeds the fixed threshold for the two ordinary
estimates. The same retained indices work for both legs and for any
choice of cost parameter above the orientation bound. -/
theorem retained_held_flags {D : FI} (w : ℕ → ℕ) (C : ℕ → ℝ)
    (retained : Set ℕ) (F₀ G₀ X Y : ℕ → Tape ℂ D.α) {B K : ℝ}
    (move : ∀ i ∈ retained,
      HeldMovement B K (C i * ((w i ^ 2 : ℕ) : ℝ)) (F₀ i) (G₀ i) (X i) (Y i)) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype (columns D).E] [DecidableEq (columns D).E]
      (i : ★ℕ), test retained i →
      ∀ {k : ★ℝ}, k = ☆((w i ^ 2 : ℕ) : ℝ) →
      ∀ {β : ★ℝ} {a : ★Arena} {c : ℕ} (o : OrientationData k β a c),
      2 * ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C i) →
      ∀ {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p (columns D).E)
        (G : Tape (★ℂ) (columns D).E),
      A.F 0 = asFlt ℂ (columns D).E ✧(X i) → G = asFlt ℂ (columns D).E ✧(Y i) →
      NearFlags (sharp k (c + 3)) (A.F 0) (asFlt ℂ (columns D).E ✧(F₀ i)) ∧
      ∃ ε : ℝ, 0 < ε ∧ NearFlags (vague k β ε) G
        (asFlt ℂ (columns D).E ✧(G₀ i)) := by
  obtain ⟨L, paid⟩ := eventually_atTop.1 (HeldMovement.eventually_paid B K)
  let R := {i | i ∈ retained ∧ L ≤ ((w i ^ 2 : ℕ) : ℝ) ∧ 1 ≤ C i}
  have near := retained_ambient_flags (D := D) 1 w C R F₀ G₀ X Y (by
    intro i hi
    exact paid _ hi.2.1 (le_mul_of_one_le_left (Nat.cast_nonneg _) hi.2.2) (move i hi.1))
  eventually M =>
  intro _ _ _ _ i hi k hk β a c o depth p _ A G hA hG
  subst k
  have large : (☆L : ★ℝ) ≤ ☆((w i ^ 2 : ℕ) : ℝ) :=
    ((‡(limited_fixed L)).lt o.huge_k).le
  have amount : (1 : ★ℝ) ≤ ☆(C i) := by
    have h : (1 : ★ℝ) ≤ ((c + 3 : ℕ) : ★ℝ) := by
      exact_mod_cast (show 1 ≤ c + 3 by omega)
    exact (one_le_mul_of_one_le_of_one_le (by norm_num) h).trans depth
  have hit : test R i := by
    unfold test at hi ⊢
    transfer +merge [hi, large, amount]
    exact ⟨hi, large, amount⟩
  exact ‡near i hit o depth A G hA hG

end SectionConjecture.LogBound.SeedEstimates.CircleSeed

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
/-- The physical source fixes the analytic continuation, and the probe
uses the original two tapes. The multiplier for the displacement can
be chosen independently of the depth used for the page. -/
theorem stage_held (r : GL Z.root.n.α ℤ)
    (eq : r.val.map (Int.castRingHom ℂ) = v.b.val)
    (wt : Z.root.n.α → ℤ)
    (adapt : Z.root.weight.map (r.val.map (Int.castRingHom ℚ)) = std (-wt))
    (hs : v.Specializes)
    (hr : ∀ p ∈ v.W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < v.r →
      d.read l u p z = push (basisMap ℂ v.order) (push (v.Ψ p z) (std v.deg)))
    (source : ∀ i ∈ retained, v.Source (ρ i) (π i))
    (active dormant : ℕ → Tape ℂ Z.root.n.α) (C : ℕ → ℝ) {rate cap : ℝ}
    (move : ∀ i ∈ retained, HeldMovement rate cap (C i * ((w i ^ 2 : ℕ) : ℝ))
      (active i) (dormant i) (q i).activeMoving (q i).dormantMoving)
    (P : ℕ) (hε : 0 < ε) (hκ : 0 < κ) :
    letI : Nonempty P₁ := ⟨ρ 0⟩
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [Fintype J]
      {I₀ : Type} [Fintype I₀] [DecidableEq I₀] [FrameIx I₀]
      (i : ★ℕ), test retained i →
      ∀ (y : ★P₁) (Hc : GL I₀ (★ℂ)) (D : GL I₀ (★ℝ)),
      y = ☆(ρ i) → GradingAt Z.root.shot y Hc →
      ∀ {k : ★ℝ} {c : ℕ} {β : ★ℝ} (m : GridSystem k ☆(A i) c) (hβ : m.Generic β)
        (width : rig.width = diskCap.width), k = ☆((w i ^ 2 : ℕ) : ℝ) →
      2 * ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C i) →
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
      let F₀ : iFlt ℂ J := ✧(active i)
      let G₀ : iFlt ℂ J := ✧(dormant i)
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
  have comparison := retained_held_flags (D := Z.root.n) w C retained active dormant
    (fun i => (q i).activeMoving) (fun i => (q i).dormantMoving) move
  eventually M =>
  intro _ _ _ I₀ _ _ _ i hi y Hc D hy grade k c β m hβ width hk depth j₀ e hj he matched
    p _ T ω sheet f back G μ spins b₀ j B₀ F₀ G₀ S a rev sound hF hG hw bound twist
    warm hc room low scale large le hp deep target
  obtain ⟨_, _, F, zero, puncture⟩ :=
    ‡(v.nominated_disk hs (d.read l u) hr ρ retained source q) low i hi
  have agree : ∀ z, z ≠ 0 → InSmallDisc p z →
      F.F z = asFlt ℂ J ✧(push v.b.val (d.read l u ⬡y z)) := by
    intro z hz small
    refine (puncture z hz small).trans ?_
    rw [hy]
    congr 1
    transfer +merge
    rfl
  obtain ⟨H, E, fwd, bwd, mark, gauge⟩ :=
    ‡(display_gauges Z.root.weight wt r adapt) j₀ e hj D m.huge_k matched
  have reads := spins F H E agree fwd bwd mark gauge
  have dorm : G = asFlt ℂ J ✧((q i).dormantMoving) :=
    ‡(v.nominated_dormant hs ρ retained source q r eq) i hi j₀ e hj he hy grade
  have o : OrientationData k β ☆(A i) c := ⟨m, hβ⟩
  obtain ⟨left, right⟩ := ‡comparison i hi hk o depth F G zero dorm
  obtain ⟨Y, ya, yd, ym, cost, _⟩ :=
    ‡(JointPlan.ProbeState.exists_block P) J m hβ sheet F₀ G₀ ω B₀ sound
      (by transfer +merge [hF]; exact hF) (by transfer +merge [hG]; exact hG) hw
  have : Giant (sExp k) := ⟨m.huge_k.exp⟩
  have : Giant (swell k β) := o.giant'
  exact ‡(stage_spins d.tree.recipe pages b w Z.root.n W g ℓ C' ε κ Pt P hε hκ)
    i hk m hβ width F G H T μ E Y F₀ G₀ ω sheet a reads rev sound hF hG hw
    ⟨ya, yd, ym⟩ cost bound left right twist mark gauge warm hc room low scale
    large le hp deep target

end SectionConjecture.LogBound.SeedEstimates.M5
