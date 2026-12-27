import SectionConjecture.LogBound.SeedEstimates.ShiftIssued
import SectionConjecture.LogBound.JointPlan.Centres.IssuedCentre
import SectionConjecture.LogBound.GridInputs.Assembly

/-!
# The issued pattern and the original centre at a single stage

Keep a single page and its actual order. The input reading is on the
preimage band for every prescribed marking and angle. Its digit restoration
gives one pattern and one disk. The representative at zero is the relabelled
probe on that very band, so the same disk meets the centre target.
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


local notation "shape₀" => r.shape sh
local notation "I₀" => fun b => n b × n b
local notation "page₀" => fun j => r.page (b.preimage (w j)) (pages j)

omit [Tangent.Current] in
private theorem width_cap : ∀ᵂ M, diskCap.width = ☆(GridInputs.cap.width) := by
  eventually M =>
  transfer
  simp [diskTherm, Therm.width, GridInputs.cap, ScaleCap]

omit [Tangent.Current] in
private theorem positive_eps (x : ℝ) (hx : 0 < x) : ∀ᵂ M, 0 < st (☆x : ★ℝ) := by
  obtain ⟨n, hn, h⟩ := Real.exists_nat_pos_inv_lt hx
  eventually M =>
  have hp : 0 < st (((☆n : ★ℕ) : ★ℝ)⁻¹) := by
    rw [‡(st_inv_fixed n)]
    exact inv_pos.mpr (by exact_mod_cast hn)
  have le : ((☆n : ★ℕ) : ★ℝ)⁻¹ ≤ ☆x := by
    transfer
    exact h.le
  exact hp.trans_le ((limited_of_st_ne_zero hp.ne').st_mono (‡(limited_fixed x)) le)

/-- Evaluate a song with the arena held fixed across the entire circle. -/
def atSong [M : World] {a : ★Arena} {Ib : B → Type} [∀ b, Finite (Ib b)]
    (x : ★(ℂ → ℝ → BlockStates Ib R a)) (z : ★ℂ) (α : ★ℝ) :
    ★(BlockStates Ib R a) := ☆(x z α)

set_option maxHeartbeats 400000 in
theorem stage_issued (P : ℕ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype (columns D).E] [DecidableEq (columns D).E]
      (i : ★ℕ) {c : ℕ} {β : ★ℝ}
      (m : GridSystem ☆((w i ^ 2 : ℕ) : ℝ) ☆(A i) c) (hβ : m.Generic β)
      (width : rig.width = diskCap.width)
      {U : Wire}
      {p : ★ℝ → Prop} [Alcove p] (F : AnalyticFrame p (columns D).E)
      (G : Tape (★ℂ) (columns D).E) (H : GL (columns D).E (★ℝ))
      (T : GL (columns D).E (★ℤ_[2])) (μ : (columns D).E → ℝ)
      (E Y : Case (columns D).E) (F₀ G₀ : iFlt ℂ (columns D).E) (ω : iVec ℝ (columns D).E)
      (sheet : Sheet ☆(A i)) {Q : ℕ} {L : Type} (z : L → ★ℂ) (mark : L → ★(N i))
      (angle : L → ★ℝ),
      let b₀ : ★CentralBand := ☆b
      let j := ☆(w i)
      let B₀ : Band := ☆(b₀.band j)
      let k := ☆((w i ^ 2 : ℕ) : ℝ)
      let S := ☆((ℓ i).S true)
      let X : Case (columns D).E := ⟨F.F 0, G, H⟩
      ∀ a : Relabel (B₀.line (columns D).E) (B₀.line (columns D).E),
      let α₀ := ☆(A i)
      ∀ x : ★(BlockStates (I₀) R α₀) → U.Register α₀,
      Emits (page₀) i diskCap.width x →
      a.Mirrors (B₀.pMap T⁻¹.val) →
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt sheet j) (m.node j)) →
      ☆(Fits P F₀) → ☆(Fits P G₀) → (∀ j, |asVec ℝ (columns D).E ω j| ≤ P) →
      CentralDisplay k Y F₀ G₀ ω → Y.Costs k Q → Valid k B₀ → BoundLE (Cost k Q) p →
      NearFlags (sharp k (c + 3)) (F.F 0) (asFlt ℂ (columns D).E F₀) →
      (∃ δ : ℝ, 0 < δ ∧ NearFlags (vague k β δ) G (asFlt ℂ (columns D).E G₀)) →
      (∀ l, st (asVec ℝ (columns D).E ω l) = μ l + st (☆(b.twist) : ★ℝ)) →
      Active.Markers k E μ → GaugeClose (Subpower k) H E.D →
      (∀ l, Case.Good k {X with F := F.F (z l)}) →
      Reads (m.toRegisterModel.recast diskCap width) (fun l => x
        (atSong (a := ☆(A i)) ☆(directNotes (R := fun _ => R) W g i ⬡(mark l))
          (z l) (angle l)))
        (fun l => untwist (dyGL T) ((Active.measure m hβ).run ☆(b₀.preimage j)
          {X with F := F.F (z l)})) →
      (∀ s, cnorm s = sExp (-S) → ∀ ν : ★(N i), ∀ α : ★ℝ,
        ☆(α ∈ Set.range (rootAngle (ℓ i))) →
        ∃ l, z l = s ∧ mark l = ν ∧ angle l = α) →
      OrientationData.ComesFromEngine ☆(A i) → 1 ≤ c →
      Wide k (OrientationData.margin Q) B₀ → BoundLE Limited p → Holds p k →
      Huge S → S ≤ k → BoundLE p (Subpower (sExp S)) → ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) →
      ((☆(Pt i) : (CircleSeed.after (☆b) ☆(w i) (☆D)).Register ☆(A i)) =
        (a.play ((JointPlan.ProbeState.probeAt sheet P k β F₀ G₀ ω).band B₀)).shift
          (diskCap.lo - rig.lo)) →
      test (admits r pages b w D W g ℓ C' ε κ Pt) i := by
  obtain ⟨n₀, hn, hk⟩ := Real.exists_nat_pos_inv_lt hκ
  eventually M =>
  intro _ _ _ _ i c β m hβ width U p _ F G H T μ E Y F₀ G₀ ω sheet Q L z mark angle
    b₀ j B₀ k S X a α₀ x emits hr sound hF hG hw display cost valid bound active dormant twist
    markers gauge good reads covers warm hc wide low scale large le hp deep target
  let o : OrientationData k β ☆(A i) c := ⟨m, hβ⟩
  obtain ⟨K, v, e, page, inputs⟩ := emits
  simp only [inputs] at reads
  have hpow : k = ☆((j ^ 2 : ℕ) : ℝ) := by
    unfold k j
    transfer +merge
    rfl
  obtain ⟨costs, near, f, y, hy, hm⟩ :=
    ‡(shift_issued (Ib := I₀) (Rb := R) (W := (shape₀).W) b) o width v e j F G H
      (dyGL T) μ E Y F₀ G₀ ω Q z
      (fun ν : ★(N i) => ☆(directNotes (R := fun _ => R) W g i ν)) mark angle (S := S) (C' := ☆(C' i))
      (T := ☆(GridInputs.cap.width)) (ε := ☆(ε / 32))
      ☆(Set.range (rootAngle (ℓ i))) hpow valid display cost bound active dormant twist markers
      gauge good reads (fun s hs ν α hα => covers s hs ν α (by transfer +merge [hα]; exact hα))
      warm hc wide low scale (dy_both T) large le hp deep
      (‡width_cap) (‡(positive_eps (ε / 32) (by positivity)))
  refine ‡(test_issued r pages b w D W g ℓ C' ε κ Pt) i v e f y page hy ?_
  have hrep := ‡(issued_centre P) m hβ sheet F₀ G₀ ω B₀ T a hr sound
    (by transfer +merge [hF]; exact hF) (by transfer +merge [hG]; exact hG) hw display
    cost valid costs.good near
  have hpos : 0 < st (((☆n₀ : ★ℕ) : ★ℝ)⁻¹) := by
    rw [‡(st_inv_fixed n₀)]
    exact inv_pos.mpr (by exact_mod_cast hn)
  rw [target]
  exact (hm _ hrep _ hpos).trans (‡(inv_le_bound (fun i => w i ^ 2) κ n₀ hk.le) i)

end SectionConjecture.LogBound.SeedEstimates.M5
