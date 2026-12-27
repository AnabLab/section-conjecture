import SectionConjecture.LogBound.SeedEstimates.IssuedRootShift
import SectionConjecture.LogBound.SeedEstimates.IssuedSpec

/-!
# One disk and one restored pattern from all original measurements

The entries of the reading are indexed before the pattern is chosen.
Use the representative clause for every entry, on the prescribed circle
of radius exp(-S), with no replacement of S by another power.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds Wire MarkedWires ValuedLattice
open JointPlan.DiskCentre CircleSeed Wire.Register
open scoped Alphabet

variable {B J : Type} [Finite J] {Ib : B → Type} [∀ b, Finite (Ib b)] {Rb : B → ℕ → Type}
    {W : J → Type} [∀ j, Finite (W j)]

set_option maxHeartbeats 400000 in
theorem shift_issued (b₀ : CentralBand) :
  ∀ᵂ M, ∀ [BandRules M] {k β : ★ℝ} {a d}
    (o : OrientationData k β a d) (width : rig.width = diskCap.width)
    {U : Wire} {K : ★(J → Region)}
    (v : ★(∀ j, SamplePages.Block Ib Rb (W j) (K j)))
    (e : ★((∀ j, panel (W j) (K j)) ≃+ U.X))
    (w : ★ℕ) {I : Type} [DecidableEq I] [Fintype I] [FrameIx I]
    {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p I)
    (G : Tape (★ℂ) I) (D : GL I (★ℝ)) (g : GL I (★ℚ_[2]))
    (μ : I → ℝ) (E Y : Case I) (F₀ G₀ : iFlt ℂ I) (ω : iVec ℝ I)
    (P : ℕ) {L : Type} (z : L → ★ℂ) {N : Type}
    (song : N → ★(ℂ → ℝ → BlockStates Ib Rb a)) (mark : L → N) (angle : L → ★ℝ)
    {S C' ε T : ★ℝ} (sector : ★(Set ℝ)),
    let b : ★CentralBand := ☆b₀
    let n : ★ℤ := ☆(-b.move (w ^ 2))
    let X : Case I := ⟨A.F 0, G, D⟩
    let C := X.shift n
    let ν := fun i => st (asVec ℝ I ω i)
    k = ☆((w ^ 2 : ℕ) : ℝ) →
    Valid k ☆(b.band w) →
    JointPlan.DiskCentre.CentralDisplay k Y F₀ G₀ ω → Y.Costs k P →
    BoundLE (Cost k P) p →
    NearFlags (sharp k (d + 3)) (A.F 0) (asFlt ℂ I F₀) →
    (∃ ε : ℝ, 0 < ε ∧ NearFlags (vague k β ε) G (asFlt ℂ I G₀)) →
    (∀ i, ν i = μ i + st (☆(b₀.twist) : ★ℝ)) →
    Active.Markers k E μ → GaugeClose (Subpower k) D E.D →
    (∀ j, Case.Good k {X with F := A.F (z j)}) →
    Reads (o.toRegisterModel.recast diskCap width) (fun j => inputs v e diskCap.width
      ☆(⬡(song (mark j)) ⬡(z j) ⬡(angle j)))
      (fun j => untwist g (o.meter.run ☆(b.preimage w) {X with F := A.F (z j)})) →
    (∀ s, cnorm s = sExp (-S) → ∀ m (α : ★ℝ), ☆(α ∈ sector) →
      ∃ j, z j = s ∧ mark j = m ∧ angle j = α) →
    OrientationData.ComesFromEngine a → 1 ≤ d →
    Wide k (OrientationData.margin P) ☆(b.band w) →
    BoundLE Limited p → Holds p k → Both Limited g →
    Huge S → S ≤ k → BoundLE p (Subpower (sExp S)) → ((d + 3 : ℕ) : ★ℝ) ≤ C' →
    diskCap.width = T → 0 < st ε →
    C.Costs k P ∧ C.NearCases k β (d + 3) Y ∧
    ∃ (f : Grid.Pattern U (CircleSeed.before b w (ixOf I)))
        (y : (CircleSeed.after b w (ixOf I)).Field a),
      (∀ m, IsSpec T k S C' ε (outputSample v e T b w (ixOf I) f (song m)) y sector) ∧
      ∀ m : (CircleSeed.after b w (ixOf I)).Register a,
        o.Rep m (untwist g (o.meter.run ☆(b.band w) C)) →
        ∀ δ : ★ℝ, 0 < st δ →
          rd (y 0) (m.shift (diskCap.lo - rig.lo)) ≤ δ * sSqrt (sLog k) := by
  eventually M =>
  intro _ k β a d o width U K v e w I _ _ _ p _ A G D g μ E Y F₀ G₀ ω P L z N song mark angle
    S C' ε T sector b n X C ν eq valid display cost bound active dormant twist markers gauge good
    reads covers warm hd wide low scale bg large le hp deep hT hε
  obtain ⟨_, _, _, _, costs, rack, near, f, rep, _⟩ :=
    ‡(issuedRootShift Ib Rb W b₀) o width v e w A G D g μ E Y F₀ G₀ ω P z
      (fun j => ☆(⬡(song (mark j)) ⬡(z j) ⬡(angle j)))
      eq valid display cost bound active dormant twist markers gauge good reads
  refine ⟨costs, near, f, ?_⟩
  refine ‡(issued_spec (Ib := Ib) (R := Rb) (W := W)) o width A g v e b w f song
    sector warm hd costs wide low scale rack rfl bg large le hp deep hT hε ?_
  intro s hs m α hα
  obtain ⟨j, rfl, rfl, rfl⟩ := covers s hs m α hα
  subst T
  exact rep j

end SectionConjecture.LogBound.SeedEstimates.M5
