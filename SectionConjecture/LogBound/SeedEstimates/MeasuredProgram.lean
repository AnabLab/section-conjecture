import SectionConjecture.LogBound.SeedEstimates.OrderedDisplay
import SectionConjecture.LogBound.SeedEstimates.StageFixed
import SectionConjecture.LogBound.SeedEstimates.MarkedReading

/-!
# One issued program at the measured return

For the moving input of the experiment, keep the charts of the
reference diagram across all marks. Measurements can use their own
input resets, while the output is identified on the finite band with
the same return as the probe. The marks here belong to one issued
occurrence. Different issued rows can have different probes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open MatrixApprox Nonstandard Wire Wire.Register HodgeState ArchSlice
open Transport.PeriodCalibration Active.Stage
open Availability Matrix PadCalculus ValuedLattice ScalarCopy.Labels MarkedSystems
open scoped Grid Alphabet
open Active JointPlan.ProbeProducts JointPlan.Centres GeometricTree
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation hiding ht Maps
open FormalFlags

universe u

variable {B : Type} {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type} {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : ℕ → Λ → PairedData}
    (pages : ∀ i l, BlockPage n R (sh l) (data i l))
    (b : CentralBand) (w : ℕ → ℕ) (D : FI)
    {k₀ : ℕ → ℝ} {a : ∀ i, ThermalData (k₀ i)} (W : ∀ i, GridW (a i) GridInputs.cap)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R b K.len → ℂ → ℝ → Smooth (n b))
    (d₀ : ∀ i, N i → ∀ b (K : Region), R b K.len → GL (n b) ℤ_[2])
    (φ : ∀ i, DigitWindows.Pattern (r.stdWire (b.preimage (w i)) (data i)).X
      (Band.regionWire (b.preimage (w i)) D).X)
    (C : ℕ → PairedData)
    (q : ∀ i, (r.stdWire (b.preimage (w i)) (data i)).W →+ (C i).W)
    (j : ∀ i, (Band.regionWire (b.preimage (w i)) D).W →+ (C i).W)

local notation "page₀" => fun j => r.page (b.preimage (w j)) (pages j)

local notation "gC" => FrameReset.central g d₀

local notation "source₀" => fun j => r.stdWire (b.preimage (w j)) (data j)
local notation "target₀" => fun j => Band.regionWire (b.preimage (w j)) D

variable (ℓ : ℕ → PrescribedBranch ℂ)

local notation "J" => Ix.E (columns D)

set_option maxHeartbeats 400000 in
/-- Trmark 298–318 and trcal 114–189. Read the whole page at each
selected mark. The relation and its two charts come from issue_reference,
the reset from the marked seats. The drop may depend on the mark, but
must be common to all its spins.

Use level_move for the bounded level shift and diskCap_width_eq for
the emitted width. Unpack Emits and match spinSong to directNotes at
the two coordinates by transfer. Apply marked_reading with G constant
one, preserving the same quotient and the actual output action. -/
theorem read_issued_spins
    (graph : ∀ i, FiniteDiagram (r.stdWire (b.preimage (w i)) (data i))
      (Band.regionWire (b.preimage (w i)) D))
    (rel : ∀ i x y, (graph i).holds x y ↔ q i x = j i y) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype J] [DecidableEq J]
      (i : ★ℕ) {c : ℕ} {β : ★ℝ}
      (m : GridSystem ☆((w i ^ 2 : ℕ) : ℝ) ☆((a i).c.fuel.A) c) (hβ : m.Generic β)
      (width : rig.width = diskCap.width)
      {p : ★ℝ → Prop} [Alcove p] (F : AnalyticFrame p J)
      (G : Tape (★ℂ) J) (H : GL J (★ℝ)) (T : GL J (★ℤ_[2])),
      let arena := ☆((a i).c.fuel.A)
      let b₀ : ★CentralBand := ☆b
      let j₀ := ☆(w i)
      let B₀ : Band := ☆(b₀.band j₀)
      let K : Band := ☆(b₀.preimage j₀)
      let k := ☆((w i ^ 2 : ℕ) : ℝ)
      let Y : ★Spin → Case J := fun θ => ⟨F.F ☆(swirl ((ℓ i).S true) θ), G, H⟩
      ☆(Function.Surjective (q i)) →
      ☆(IssuedCharts.Presents ((source₀) i) ((target₀) i) (C i) (q i) (j i) (φ i)) →
      Valid k B₀ →
      (∀ ν : ★(N i), ∃ (U : Wire) (out : ★(BlockStates n R arena) → U.Register arena)
          (s : Hom U U),
        Emits (page₀) i diskCap.width out ∧
        ☆(HEq s (FrameReset.wireChange (d₀ i ν) ((page₀) i))) ∧
        (∀ θ, (Y θ).Good k) ∧
        ReadsGraph (b := m.toRegisterModel.recast diskCap width)
          (Active.measure m hβ) K s T 1
          (X := ☆((source₀) i)) (Y := ☆((target₀) i)) ☆((graph i).holds)
          (fun θ => out (spinSong (A := fun i => (a i).c.fuel.A) W g ℓ i (ν, θ))) Y (fun _ => 1)) →
      ∀ ν : ★(N i), ∀ θ : ★Spin,
        let z := ☆(swirl ((ℓ i).S true) θ)
        let α := ☆(rootAngle (ℓ i) θ)
        let v : Samples ☆((a i).c.fuel.A) (CircleSeed.after (☆b) ☆(w i) (☆D)) :=
          ☆(direct (A := fun t => (a t).c.fuel.A) (R := fun _ => R)
            r pages b w D W gC i (φ i) ν)
        (m.toRegisterModel.recast diskCap width).Rep (v.at z α)
          (untwist (dyGL T) ((Active.measure m hβ).run B₀
            ((Y θ).shift ☆(-b₀.move (j₀ ^ 2))))) := by
  eventually M =>
  intro _ _ _ _ i c β m hβ width p _ F G H T arena b₀ j₀ B₀ K k Y onto chart valid measured
    ν θ z α v
  obtain ⟨U, out, s, emit, reset, good, read⟩ := measured ν
  obtain ⟨K', v', e', page, hx⟩ := emit
  have cap : diskCap.width = ☆(GridInputs.cap.width) := by
    rw [‡diskCap_width_eq]
    transfer
    exact GridInputs.width.symm
  have scale : k = ☆((j₀ ^ 2 : ℕ) : ℝ) := by
    unfold k j₀
    transfer +merge
    rfl
  have low : Limited (level (sLog k) ☆(-b₀.move (j₀ ^ 2))) := by
    rw [‡(level_move b) j₀ scale m.huge_k]
    exact Limited.map_real realEmbed _
  have song (l : ★Spin) : spinSong (A := fun i => (a i).c.fuel.A) W g ℓ i (ν, l) =
      (☆(directNotes (A := fun t => (a t).c.fuel.A) (R := fun _ => R) W g i ν
        ⬡(☆(swirl ((ℓ i).S true) l)) ⬡(☆(rootAngle (ℓ i) l))) :
          ★(BlockStates n R ☆((a i).c.fuel.A))) := by
    unfold spinSong atSong
    transfer +merge
    rfl
  have notes : (fun l : ★Spin => out (spinSong (A := fun i => (a i).c.fuel.A) W g ℓ i (ν, l))) =
      fun l : ★Spin => inputs (a := ☆((a i).c.fuel.A)) v' e' ☆(GridInputs.cap.width)
        ☆(directNotes (A := fun t => (a t).c.fuel.A) (R := fun _ => R) W g i ν
          ⬡(☆(swirl ((ℓ i).S true) l)) ⬡(☆(rootAngle (ℓ i) l))) := by
    funext l
    rw [hx, cap, song l]
  rw [notes] at read
  have h := ‡(marked_reading r pages b w D W g d₀ φ C q j graph rel) i v' e' page onto chart ν
    (r₀ := m.toRegisterModel.recast diskCap width) (Active.measure m hβ)
    (fun l : ★Spin => ☆(swirl ((ℓ i).S true) l)) (fun l : ★Spin => ☆(rootAngle (ℓ i) l))
    Y (fun _ => 1) T s valid good (fun _ => Both.one) low reset read θ
  rw [one_mul] at h
  exact h

variable (C' : ℕ → ℝ) (ε κ : ℝ)
    (Pt : ∀ i, (a i).c.fuel.A (Band.regionWire (b.band (w i)) D).X)

set_option maxHeartbeats 400000 in
/-- The original shifted probe and every observed mark use the same
ordered output on the finite band. In the application u records the
final marked return times the inverse of the ticket change. The
representative may vary with the mark. Only its finite action enters.

The one pattern and ordered page precede the choice of disk, and that
disk precedes the quantifier over the marks in AdmitsUsing. -/
theorem admit_measured
    (graph : ∀ i, FiniteDiagram (r.stdWire (b.preimage (w i)) (data i))
      (Band.regionWire (b.preimage (w i)) D))
    (rel : ∀ i x y, (graph i).holds x y ↔ q i x = j i y)
    (P : ℕ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype J] [DecidableEq J]
      (i : ★ℕ) {c : ℕ} {β : ★ℝ}
      (m : GridSystem ☆((w i ^ 2 : ℕ) : ℝ) ☆((a i).c.fuel.A) c) (hβ : m.Generic β)
      (width : rig.width = diskCap.width)
      {p : ★ℝ → Prop} [Alcove p] (F : AnalyticFrame p J)
      (G : Tape (★ℂ) J) (H : GL J (★ℝ)) (T : GL J (★ℤ_[2]))
      (μ : J → ℝ) (E Z : Case J) (F₀ G₀ : iFlt ℂ J) (ω : iVec ℝ J)
      (sheet : Sheet ☆((a i).c.fuel.A)) {Q : ℕ}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      (e₀ : D.α ≃ J), Coordinates D e₀ →
      let arena := ☆((a i).c.fuel.A)
      let b₀ : ★CentralBand := ☆b
      let j₀ := ☆(w i)
      let B₀ : Band := ☆(b₀.band j₀)
      let K : Band := ☆(b₀.preimage j₀)
      let k := ☆((w i ^ 2 : ℕ) : ℝ)
      let Y : ★Spin → Case J := fun θ => ⟨F.F ☆(swirl ((ℓ i).S true) θ), G, H⟩
      let S := ☆((ℓ i).S true)
      ∀ ρ : Relabel (B₀.line J) (B₀.line J),
      ☆(Function.Surjective (q i)) →
      ☆(IssuedCharts.Presents ((source₀) i) ((target₀) i) (C i) (q i) (j i) (φ i)) →
      ρ.Mirrors (B₀.pMap T⁻¹.val) →
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt sheet j) (m.node j)) →
      ☆(Fits P F₀) → ☆(Fits P G₀) → (∀ j, |asVec ℝ J ω j| ≤ P) →
      CentralDisplay k Z F₀ G₀ ω → Z.Costs k Q → BoundLE (Cost k Q) p →
      NearFlags (sharp k (c + 3)) (F.F 0) (asFlt ℂ J F₀) →
      (∃ δ : ℝ, 0 < δ ∧ NearFlags (vague k β δ) G (asFlt ℂ J G₀)) →
      (∀ l, st (asVec ℝ J ω l) = μ l + st (☆(b.twist) : ★ℝ)) →
      Active.Markers k E μ → GaugeClose (Subpower k) H E.D →
      Valid k K →
      (∀ ν : ★(N i), ∃ (U : Wire) (out : ★(BlockStates n R arena) → U.Register arena)
          (s : Hom U U) (u : iGL ℤ_[2] I) (v : iGL ℤ_[2] J)
          (p₀ : ★(GL D.α ℤ_[2])) (e : D.α ≃ I) (X : ★Spin → Case I),
        let A := basisMap (★ℤ) (e₀.symm.trans e).symm
        let B := basisMap (★ℤ) (e₀.symm.trans e)
        Emits (page₀) i diskCap.width out ∧
        ☆(HEq s (FrameReset.wireChange (d₀ i ν) ((page₀) i))) ∧
        Coordinates D e ∧
        ☆((⟨⬡(ixOf I), u⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨D,p₀⟩) ∧
        ☆((⟨⬡(ixOf J), v⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨D,p₀⟩) ∧
        K.pMap (asGL ℤ_[2] J v).val = K.pMap T.val ∧
        (∀ θ, (X θ).Good k) ∧
        (∀ θ, (Y θ).F = FlagInterpolation.push ((A.map zReal).map cxMap) (X θ).F) ∧
        (∀ θ, (Y θ).G = FlagInterpolation.push ((A.map zReal).map cxMap) (X θ).G) ∧
        (∀ θ, ComparisonGauge (Subpower k) (X θ).D (Y θ).D (A.map zReal)) ∧
        (∀ θ, ComparisonGauge (Subpower k) (Y θ).D (X θ).D (B.map zReal)) ∧
        ReadsGraph (b := m.toRegisterModel.recast diskCap width)
          (Active.measure m hβ) K s (asGL ℤ_[2] I u) 1
          (X := ☆((source₀) i)) (Y := ☆((target₀) i)) ☆((graph i).holds)
          (fun θ => out (spinSong (A := fun i => (a i).c.fuel.A) W g ℓ i (ν, θ))) X (fun _ => 1)) →
      OrientationData.ComesFromEngine ☆((a i).c.fuel.A) → 1 ≤ c →
      Wide k (OrientationData.margin Q) B₀ → BoundLE Limited p → Holds p k →
      Huge S → S ≤ k → BoundLE p (Subpower (sExp S)) → ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) →
      ((☆(Pt i) : (CircleSeed.after (☆b) ☆(w i) (☆D)).Register ☆((a i).c.fuel.A)) =
        (ρ.play ((JointPlan.ProbeState.probeAt sheet P k β F₀ G₀ ω).band B₀)).shift
          (diskCap.lo - rig.lo)) →
      test (admitsUsing r pages b w D W gC ℓ C' ε κ Pt φ) i := by
  eventually M =>
  intro _ _ _ _ i c β m hβ width p _ F G H T μ E Z F₀ G₀ ω sheet Q I _ _ _ e₀ he₀
    arena b₀ j₀ B₀ K k Y S ρ onto chart hr sound hF hG hw display cost bound active
    dormant twist markers gauge valid measured warm hc wide low scale large le hp deep target
  refine ‡(stage_fixed (A := fun t => (a t).c.fuel.A) r pages b w D W gC ℓ C' ε κ Pt φ P hε hκ)
    i m hβ width F G H T μ E Z F₀ G₀ ω sheet ρ hr sound hF hG hw display cost bound active
    dormant twist markers gauge ?_ warm hc wide low scale large le hp deep target
  refine ‡(read_issued_spins r pages b w D W g d₀ φ C q j ℓ graph rel)
    i m hβ width F G H T onto chart wide.1 ?_
  intro ν
  obtain ⟨U, out, s, u, v, p₀, e, X, emit, reset, he, hu, hv, post, good, act, dorm,
    fwd, rev, read⟩ := measured ν
  obtain ⟨gy, v', hv', read'⟩ := ‡(ReadsGraph.ordered D) e e₀ he he₀ u p₀ X Y hu
    valid good markers (fun _ => gauge) act dorm fwd rev read
  have same : v' = v := by
    transfer +merge [hv, hv']
    exact eq_of_heq (Sigma.mk.inj (hv'.trans hv.symm)).2
  subst v'
  refine ⟨U, out, s, emit, reset, gy, ?_⟩
  unfold ReadsGraph at read' ⊢
  rw [post] at read'
  exact read'

end SectionConjecture.LogBound.SeedEstimates.M5
