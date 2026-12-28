import SectionConjecture.LogBound.SeedEstimates.HeldLanding
import SectionConjecture.LogBound.SeedEstimates.IssuedAt
import SectionConjecture.LogBound.SeedEstimates.MarkedLanding

/-!
# Issuing the original moving probe at a held mark

Use the reference, transported field and measured data of the registered
window. The analytic chart may have a different column order, but the
set of marks and the Betti change are fixed. The probe uses the original
moving tapes, at the scale of the same measured stage.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree SeedCategory FlagRealization
open FlagInterpolation hiding ht Maps
open Wire Wire.Register ValuedLattice Schanuel Circuit MarkedWires Arena DigitWindows LeafSeat
open CircleSeed M5 Active ScalarCopy.Labels JointPlan.DiskCentre ArchSlice
open Presentation CAT VolumeComparison Seating SeedCompilation Adapter LimitStates
open JointPlan.ProbeProducts JointPlan.Centres Transport.PeriodCalibration
open JointPlan.Centres.WireSide Active.Stage Requests
open scoped LaurentSeries Alphabet Grid

universe z v v'

variable {K : IntermediateField ℚ ℂ} {Z : SystemData} [Tangent.Current]
    {D₀ : Desk K} {d E : Subtype (principal D₀)} {N : Generators d} {B : Tests N}

variable {ι : Type} [Finite ι]

namespace LivePlan

variable (s : LivePlan (admissible d B.selection) E)
    {π : MvPolynomial ι ℚ →+* E.1.A} {onto : Function.Surjective π}

local notation "J" => Ix.E (columns s.root.n)

set_option maxHeartbeats 400000 in
/-- The source supplies the actual physical tapes. The two original
tapes and the multiplier for their common displacement are independent
of the page constant. The multiplier is read back at the given stage. -/
def HeldIssuedOn (W : Set E.1.Mark) (win : (s.table π onto).Window s.plan)
    (wt : s.root.n.α → ℤ) (cap mref : ℕ) (f : Pass E.1 Z.X.H)
    (r : Z.X.H.A) (T : Set E.1.A) : Prop :=
  let p := s.plan
  let req := requests.{z,v} (B := B) p s.allowed
  ∀ (ρ : ℕ → EmbeddingReturn E.1) (retained : Set ℕ)
    {I X O : FI} {h t r₀ : ℕ} {M₀ : ℕ → Matrices s.root.n I X O h t r₀}
    (raw : ∀ i, RawBlocks (M₀ i)), (∀ i ∈ retained, win.Source (ρ i) (M₀ i)) →
  ∀ (P : ℕ) (b : CentralBand) (len : ℕ → ℕ),
    (OrientationData.margin cap : ℝ) ≤ b.reach → (OrientationData.margin P : ℝ) ≤ b.reach →
  ∀ (active dormant : ℕ → Tape ℂ s.root.n.α) (C : ℕ → ℝ) {rate bound : ℝ},
  (∀ i ∈ retained, HeldMovement rate bound (C i * ((len i ^ 2 : ℕ) : ℝ))
    (active i) (dormant i) (raw i).activeMoving (raw i).dormantMoving) →
  ∀ {A : ℕ → Type} {R : p.tree.Code → ℕ → Type} (ℓ : ℕ → PrescribedBranch ℂ)
    (w : ∀ i, A i → ∀ c (K : Region), R c K.len → EmbeddingReturn E.1)
    (pick : ∀ c i, R c (b.preimage (len i)).len)
    {O₀ : ℕ → Arena} (marks : ∀ i, ℤ → ComplexState (O₀ i) GridInputs.cap Unit)
    (C' : ℕ → ℝ) (ε κ : ℝ) (Pt : ∀ i, O₀ i (Band.regionWire (b.band (len i)) s.root.n).X),
  0 < ε → 0 < κ →
  let band := fun i => b.preimage (len i)
  let seats := allocation p (band := band) pick
  let land := fun i (ν : A i) a K j => atLanding (w i ν a K j)
  let g := Requests.table (B := B) p s.allowed ℓ land (fun a => (at_code.{z,v} (B := B) p s.allowed a).1)
  letI : Nonempty (EmbeddingReturn E.1) := ⟨ρ 0⟩
  ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M] [TwoAdic M]
    [Fintype J] (a : Head ☆Z), ☆(Z.X.H.loc a r ≠ 0) →
  ∃ x₀ : ★E.1.Mark, ☆(f.lift ⬡x₀ = a) ∧
  ∀ {S : Transport.Scale} {v₀ : S.Pick → Jump ☆Z}, Availability.Stage S ☆Z a v₀ →
  ∃ (mark : S.Pick → ★(EmbeddingReturn E.1)) (ψ : E.1.A →+* S.K),
    (∀ q, ☆((⬡(mark q)).x = ⬡x₀)) ∧ (∀ q, ☆((⬡(mark q)).pass f = ⬡(v₀ q))) ∧
    (∀ r ∈ T, S.K.subtype (ψ r) = ☆(E.1.eval ⬡x₀ r)) ∧
    (∀ q, ∀ r ∈ T, S.twist q (ψ r) = ☆(E.1.eval (⬡(mark q)).y r)) ∧
    (GeometricTree.Stage.mk ψ mark).entries p ∧
  ∀ (measured : Set S.Pick), (∀ q ∈ measured, LowJump ☆Z S.k (v₀ q)) →
  ∃ (jump : ∀ c l, S.Pick → Jump ☆((req c).ask l).X)
    (ref : ∀ c l, ((req c).ask l).Reference (GeometricTree.Stage.mk ψ mark) measured (jump c l)),
    (∀ c l p, ☆((((req c).ask l).chain.back ⬡(mark p)).pass ((req c).ask l).f = ⬡(jump c l p))) ∧
    RealizedAt p (GeometricTree.Stage.mk ψ mark) mref
      (fun c => (req c).run (fun l => (ref c l).atReference)) ∧
  ∀ {L₀ : Type v'} (y : L₀ → ★(EmbeddingReturn E.1)), (∀ c, ☆((⬡(y c)).y ∈ W)) →
  ∀ pk : L₀ → S.Pick, (∀ c, pk c ∈ measured) → ∀ c : L₀,
  ∀ (i : ★ℕ), test retained i → y c = ☆(ρ i) →
  ∀ {a₀ : ℕ} {β : ★ℝ} (m : GridSystem S.k ☆(O₀ i) a₀) (_hβ : m.Generic β),
  β ∈ Set.Icc S.b₀ S.b₁ →
  S.k = ☆((len i ^ 2 : ℕ) : ℝ) → OnSheet marks i m.W →
  ☆((ℓ i).S true) = S.k ^ β → ☆((ℓ i).S false) = S.C * S.k →
  ☆(C i) = S.C → 2 * ((a₀ + 3 : ℕ) : ★ℝ) ≤ S.C → OrientationData.ComesFromEngine ☆(O₀ i) →
  (∀ x (ν : ★(A i)), ☆((w i ν x (band i) (pick x i)).y = (⬡(y c)).y)) →
  ∀ (j₀ : s.root.n.α ≃ J), Coordinates s.root.n j₀ →
  ∀ (reset : GL J (★ℤ_[2])) (ω : iVec ℝ J) (sheet : Sheet ☆(O₀ i)),
  let k := S.k
  let b₀ : ★CentralBand := ☆b
  let j := ☆(len i)
  let B₀ : Band := ☆(b₀.band j)
  let F₀ : iFlt ℂ J := ✧(active i)
  let G₀ : iFlt ℂ J := ✧(dormant i)
  ∀ a : Relabel (B₀.line J) (B₀.line J),
  a.Mirrors (B₀.pMap reset⁻¹.val) →
  (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt sheet j) (m.node j)) →
  ☆(Fits P F₀) → ☆(Fits P G₀) → (∀ j, |asVec ℝ J ω j| ≤ P) →
  (∀ l, st (asVec ℝ J ω l) =
    (wt (j₀.symm l) : ℝ) / 2 + st (☆(b.twist) : ★ℝ)) →
  1 ≤ a₀ → ((a₀ + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) →
  ((☆(Pt i) : (CircleSeed.after (☆b) ☆(len i) (☆s.root.n)).Register ☆(O₀ i)) =
    (a.play ((JointPlan.ProbeState.probeAt sheet P k β F₀ G₀ ω).band B₀)).shift
      (diskCap.lo - rig.lo)) →
  test (admits p.tree.recipe (fun i x => (seats x).page i) b len s.root.n marks g ℓ C' ε κ Pt) i

variable {s}

set_option maxHeartbeats 400000 in
/-- One cap suffices for all the integral changes of a registered window.
Keep the original inlet and reference. Only the last implication, which
reads the probe on the sheet, uses the held comparison. -/
theorem LandingAt.held_issued {x : E.1.A}
    (h : LandingAt.{z,v} (B := B) s π onto x) (cap mref : ℕ) :
    ∃ cap' : ℕ, cap ≤ cap' ∧ mref ≤ cap' ∧
    ∀ W : Set E.1.Mark, W.Nonempty → IsCompact W → (∀ y ∈ W, E.1.eval y x ≠ 0) →
    ∀ (win : (s.table π onto).Window s.plan) (basis : GL s.root.n.α ℤ)
      (wt : s.root.n.α → ℤ), win.W = {y | y.y ∈ W} → win.Specializes →
      basis.val.map (Int.castRingHom ℂ) = win.b.val →
      s.root.weight.map (basis.val.map (Int.castRingHom ℚ)) = std (-wt) →
    ∀ {f : Pass E.1 Z.X.H} {inlet : Z.X.H.A} {T : Set E.1.A},
      IssuedOn.{z,v,v'} (B := B) (Z := Z) s W win wt cap mref f inlet T →
      HeldIssuedOn.{z,v,v'} (B := B) (Z := Z) s W win wt cap' mref f inlet T := by
  let _ : HodgeMetric.Rules := HodgeMetric.rules
  have disc := Availability.certifyArcs HodgeMetric.settled
  obtain ⟨_, l, r, _, _, _, _, landing⟩ := h
  let q := requests.{z,v} (B := B) s.plan s.allowed
  let fuel := max (max (Finset.univ.sup fun x => (q x).exponent) mref) (s.plan.fuelBound r)
  let cap' := max cap fuel
  have le : cap ≤ cap' := le_max_left _ _
  have enough : fuel ≤ cap' := le_max_right _ _
  have mcap : mref ≤ fuel := (le_max_right ..).trans (le_max_left ..)
  refine ⟨cap', le, mcap.trans enough, ?_⟩
  intro W hW compact reg
  obtain ⟨u, radius, pos, _, est, per, matchU, base, _, window, _, _, spec, _, read⟩ :=
    landing W hW compact reg
  intro win basis wt same hs basis_eq adapt f inlet T original
  let chart : (s.table π onto).Window s.plan := { base with b := win.b }
  have chartSpec : chart.Specializes := spec
  have read' : ∀ p ∈ chart.W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < chart.r →
      s.plan.read l u p z = push (MatrixApprox.basisMap ℂ chart.order)
        (push (chart.Ψ p z) (std chart.deg)) := by
    intro p hp z hz hr
    exact (read p hp z hz hr).trans (congrArg (push (MatrixApprox.basisMap ℂ base.order))
      (base.shows p hp z hz hr).eq.symm)
  unfold HeldIssuedOn
  intro p req ρ retained I X O h t r₀ M₀ raw source P b len room disp active dormant C rate bound
    move A R ℓ w pick O₀ marks C' ε κ Pt hε hκ band seats land g
  have oldRoom : (OrientationData.margin cap : ℝ) ≤ b.reach := by
    apply le_trans _ room
    unfold OrientationData.margin
    gcongr
  have reference := original ρ retained raw source P b len oldRoom disp
    ℓ w pick marks C' ε κ Pt hε hκ
  have physical : ∀ i ∈ retained, chart.Source (ρ i) (M₀ i) := by
    intro i hi
    have landed := (win.source_iff_lands hs (raw i)).mp (source i hi)
    apply (chart.source_iff_lands chartSpec (raw i)).mpr
    refine ⟨?_, landed.active, landed.dormant⟩
    change ρ i ∈ base.W
    rw [window, ← same]
    exact landed.inside
  have weights := Requests.reference_weights.{z,v} (B := B) Coordinates.rational_flag s.plan s.allowed
  have spins := Requests.window_spins.{z,v,v'} (B := B) s.plan s.allowed ℓ w b len pick marks
    l u W compact pos matchU r est per mref basis chart.b basis_eq
  have page := M5.stage_held chart l u ρ retained raw (fun i x => (seats x).page i) b len
    marks g ℓ C' ε κ Pt basis basis_eq wt adapt chartSpec read' physical active dormant C move P hε hκ
  have strict := s.plan.strict_gauge s.root.weight s.strict
  dsimp only at weights spins page reference
  eventually M =>
  intro _ _ _ _ _ finJ a ha
  obtain ⟨x₀, lift, stage⟩ := ‡reference a ha
  refine ⟨x₀, lift, ?_⟩
  intro S v₀ run
  have ok := run.good
  have : Giant S.k := ok.giant
  obtain ⟨mark, ψ, home, returns, here, there, entries, issue⟩ := stage run
  refine ⟨mark, ψ, home, returns, here, there, entries, ?_⟩
  intro measured low
  obtain ⟨jump, ref, issued, evs, _⟩ := issue measured low
  refine ⟨jump, ref, issued, evs, ?_⟩
  obtain ⟨I₀, _, _, _, X₀, L, D, ev, node, arrows, _, _, fixed, _, costs⟩ := evs
  let input := fun x j => PairRequest.Reference.atReference.{z,v} (ref x j)
  have big : ∀ β ∈ Set.Icc S.b₀ S.b₁, Huge (S.k ^ β) :=
    fun _ h => ok.k.rpow_of_st (ok.beta_pos h)
  intro L₀ y hy
  have mem : ∀ c, ☆(⬡(y c) ∈ {v : EmbeddingReturn E.1 | v.y ∈ W}) := by
    intro c
    have h := hy c
    transfer +merge [h]
    exact h
  obtain ⟨H, grades, placed⟩ := ‡spins ev y ref node arrows fixed costs big mem hy
  intro pk paid c
  have leaf := ‡weights input ok (‡disc S ok) (pk c) (paid c)
  obtain ⟨e₀, he₀, matched⟩ := ‡strict ev (pk c) arrows (by rw [node]; exact leaf)
  intro i hi nominated a₀ β m hβ beta height sheet sample cusp clock depth warm common j₀ hj₀
    reset ω display k b₀ j B₀ F₀ G₀ a mirror sound hF hG hw twist hc deep target
  have charge : 2 * ((a₀ + 3 : ℕ) : ★ℝ) ≤ ☆(C i) := clock.symm ▸ depth
  have width := (‡diskCap_width).symm
  have huge : Huge ☆((ℓ i).S true) := sample.symm ▸ big β beta
  have le : ☆((ℓ i).S true) ≤ S.k := by
    have lt := (ok.beta beta).lt_of_st_lt Limited.one (by simpa using ok.beta_lt beta)
    rw [sample]
    exact (RealAPI.rpow_le_rpow_of_exponent_le ok.k.one_le lt.le).trans_eq
      (RealAPI.rpow_one S.k)
  have sub : BoundLE (Poly S.k) (Subpower (sExp ☆((ℓ i).S true))) := by
    rw [sample]
    exact (show OrientationData S.k β ☆(O₀ i) a₀ from ⟨m,hβ⟩).jump.lift
  have scale : Holds (Poly S.k) S.k := ⟨1, by
    change |S.k| ≤ S.k ^ 1
    rw [pow_one, abs_of_nonneg ok.k.nonneg]⟩
  let _ : Fintype (ScalarCopy.Labels.columns (s.table π onto).root.n).E := finJ
  refine ‡page i hi (y c) (H c) (D (pk c)) nominated (grades c) m hβ width height charge j₀ e₀ hj₀
    he₀ matched (p := Poly S.k) reset ω display ?_ a mirror sound hF hG hw BoundLE.costPoly
    twist warm hc disp (BoundLE.subpower.trans BoundLE.poly) scale huge le sub deep target
  intro F H₀ block away fwd rev markers gauge
  exact placed pk paid cap' enough room c i m hβ width beta height sheet sample cusp
    ok.C depth warm common j₀ e₀ hj₀ he₀ F H₀ reset block _ sub away fwd rev markers gauge

end LivePlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
